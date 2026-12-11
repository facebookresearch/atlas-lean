/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.IntegralDomain
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNegation
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference

/-!
# Rainbow number of `x - y = z ^ k` modulo a prime for even `k`

For a prime `p` and even `k`, the least `r ≥ 3` such that every exact `r`-coloring of `ZMod p`
has a rainbow solution of `x - y = z ^ k` is `3` when every prime factor of `p - 1` divides
`k`, and `4` otherwise (`MetaMathlibExt.rainbowNumber_powDiff_of_even`).

When the divisibility condition holds and `k > 0`, a common iterate sends every unit to `1`,
so an exact rainbow-free `3`-coloring would take only two values; for `k = 0` a consecutive
pair with distinct colors gives a rainbow solution directly. Otherwise a unit of prime order
outside the orbit of `1` yields an exact rainbow-free `3`-coloring constant on power orbits,
and merging two colors of an exact `4`-coloring gives a rainbow solution from the zero color
class. The common-iterate and prime-order arguments follow the proof of Proposition 1, and
the sufficiency direction of the rainbow-free characterization follows the proof of
Theorem 5.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 7
  (`integers-2024-A105-thm-7`).
* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Proposition 1
  (`integers-2024-A105-prop-1`).
* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 5
  (`integers-2024-A105-thm-5`).
-/

namespace MetaMathlibExt

/-- Power-orbit transitivity for iterated `k`-th powers. -/
private theorem orbit_trans (p k : ℕ) {a b c : ZMod p}
    (h1 : ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n)
    (h2 : ∃ i j : ℕ, b ^ k ^ i = c ^ k ^ j) :
    ∃ m' n' : ℕ, a ^ k ^ m' = c ^ k ^ n' := by
  obtain ⟨m, n, hab⟩ := h1
  obtain ⟨i, j, hbc⟩ := h2
  refine ⟨m + i, j + n, ?_⟩
  calc
    a ^ k ^ (m + i) = (a ^ k ^ m) ^ k ^ i := by rw [pow_add k, pow_mul]
    _ = (b ^ k ^ n) ^ k ^ i := congrArg (· ^ k ^ i) hab
    _ = (b ^ k ^ i) ^ k ^ n := by rw [← pow_mul, ← pow_mul, mul_comm (k ^ n)]
    _ = (c ^ k ^ j) ^ k ^ n := congrArg (· ^ k ^ n) hbc
    _ = c ^ k ^ (j + n) := by rw [pow_add k, pow_mul]

/-- For a positive exponent `k`, an element in the power orbit of zero is zero. -/
private theorem eq_zero_of_orbit (p k : ℕ) [Fact p.Prime] (hk0 : 0 < k) {a b : ZMod p}
    (h : ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) (ha : a = 0) : b = 0 := by
  obtain ⟨m, n, hmn⟩ := h
  subst ha
  rw [zero_pow (pow_ne_zero m hk0.ne')] at hmn
  exact (pow_eq_zero_iff (pow_ne_zero n hk0.ne')).mp hmn.symm

/-- For `k > 0`, a coloring constant on power orbits, with zero alone in its color class and
symmetric under negation, has no rainbow solution of `x - y = z ^ k`. -/
private theorem rainbowFree_of_zero_singleton_mono_neg (p k : ℕ) [Fact p.Prime]
    (c : ZMod p → Fin 3) (hk0 : 0 < k)
    (h0 : ∀ a : ZMod p, c a = c 0 → a = 0)
    (hcomp : ∀ a b : ZMod p, (∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) → c a = c b)
    (hneg : ∀ a : ZMod p, c (-a) = c a) :
    ∀ x y z : ZMod p, x - y = z ^ k → ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := by
  intro x y z hsol hdist
  obtain ⟨hxy, hyz, hxz⟩ := hdist
  have e1 : c x ∉ ({c y, c z} : Finset (Fin 3)) := by simp [hxy, hxz]
  have e2 : c y ∉ ({c z} : Finset (Fin 3)) := by simp [hyz]
  have hcard : ({c x, c y, c z} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem e1, Finset.card_insert_of_notMem e2,
      Finset.card_singleton]
  have huniv : ({c x, c y, c z} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hcard, Fintype.card_fin])
  have h0mem : c 0 ∈ ({c x, c y, c z} : Finset (Fin 3)) := by
    rw [huniv]
    exact Finset.mem_univ _
  have hmem : c 0 = c x ∨ c 0 = c y ∨ c 0 = c z := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h0mem
  rcases hmem with h | h | h
  · have hx : x = 0 := h0 x h.symm
    subst hx
    rw [zero_sub] at hsol
    have h1 : c z = c (-y) := hcomp z (-y) ⟨1, 0, by simpa using hsol.symm⟩
    have hczy : c z = c y := h1.trans (hneg y)
    exact hyz hczy.symm
  · have hy : y = 0 := h0 y h.symm
    subst hy
    rw [sub_zero] at hsol
    have hcxz : c x = c z := hcomp x z ⟨0, 1, by simpa using hsol⟩
    exact hxz hcxz
  · have hz : z = 0 := h0 z h.symm
    subst hz
    rw [zero_pow hk0.ne'] at hsol
    have hxx : x = y := sub_eq_zero.mp hsol
    exact hxy (congrArg c hxx)

open scoped Classical in
/-- The power-orbit three-coloring: zero gets color `0`, units in the power orbit of `1` get
color `1`, and the other units get color `2`. It is exact when some unit lies outside the orbit
of `1` (`surjective_thm7color`), and rainbow-free for even positive `k`
(`rainbowFree_thm7color`). -/
private noncomputable def thm7color (p k : ℕ) (a : ZMod p) : Fin 3 :=
  if a = 0 then 0 else if (∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n) then 1 else 2

/-- The orbit coloring sends zero to zero. -/
private theorem thm7color_zero (p k : ℕ) (a : ZMod p) (ha : a = 0) :
    thm7color p k a = 0 := by
  simp only [thm7color, ite_eq_left ha]

/-- The orbit coloring sends units reaching one to one. -/
private theorem thm7color_one (p k : ℕ) (a : ZMod p) (ha : a ≠ 0)
    (h : ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n) : thm7color p k a = 1 := by
  simp only [thm7color, ite_eq_right ha, ite_eq_left h]

/-- The orbit coloring sends other units to two. -/
private theorem thm7color_two (p k : ℕ) (a : ZMod p) (ha : a ≠ 0)
    (h : ¬ ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n) : thm7color p k a = 2 := by
  simp only [thm7color, ite_eq_right ha, ite_eq_right h]

/-- The orbit coloring is exact when some unit stays outside the orbit of one. -/
private theorem surjective_thm7color (p k : ℕ) [Fact p.Prime] (a₂ : ZMod p) (ha₂ : a₂ ≠ 0)
    (h₂ : ¬ ∃ m n : ℕ, a₂ ^ k ^ m = (1 : ZMod p) ^ k ^ n) :
    Function.Surjective (thm7color p k) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact ⟨0, thm7color_zero p k 0 rfl⟩
  | ⟨1, _⟩ => exact ⟨1, thm7color_one p k 1 one_ne_zero ⟨0, 0, rfl⟩⟩
  | ⟨2, _⟩ => exact ⟨a₂, thm7color_two p k a₂ ha₂ h₂⟩
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

open scoped Classical in
/-- The orbit coloring is rainbow-free for even positive exponents `k`. -/
private theorem rainbowFree_thm7color (p k : ℕ) [Fact p.Prime] (hk : Even k) (hk0 : 0 < k) :
    ∀ x y z : ZMod p, x - y = z ^ k →
      ¬ (thm7color p k x ≠ thm7color p k y ∧ thm7color p k y ≠ thm7color p k z ∧
        thm7color p k x ≠ thm7color p k z) := by
  apply rainbowFree_of_zero_singleton_mono_neg p k (thm7color p k) hk0
  · intro a ha
    by_cases ha0 : a = 0
    · exact ha0
    · exfalso
      have h1 : thm7color p k a = 1 ∨ thm7color p k a = 2 := by
        by_cases h : ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n
        · exact Or.inl (thm7color_one p k a ha0 h)
        · exact Or.inr (thm7color_two p k a ha0 h)
      have h0 : thm7color p k 0 = 0 := thm7color_zero p k 0 rfl
      rw [h0] at ha
      rcases h1 with h1 | h1 <;> rw [h1] at ha <;> exact absurd ha (by decide)
  · intro a b hab
    obtain ⟨m, n, hmn⟩ := hab
    have hba : ∃ m n : ℕ, b ^ k ^ m = a ^ k ^ n := ⟨n, m, hmn.symm⟩
    have h0iff : (a = 0) ↔ (b = 0) :=
      ⟨fun ha0 => eq_zero_of_orbit p k hk0 ⟨m, n, hmn⟩ ha0,
        fun hb0 => eq_zero_of_orbit p k hk0 hba hb0⟩
    have h1iff : (∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n) ↔
        (∃ m n : ℕ, b ^ k ^ m = (1 : ZMod p) ^ k ^ n) :=
      ⟨fun h => orbit_trans p k hba h, fun h => orbit_trans p k ⟨m, n, hmn⟩ h⟩
    simp only [thm7color, h0iff, h1iff]
  · intro a
    have hbase : ∃ m n : ℕ, (-a) ^ k ^ m = a ^ k ^ n := ⟨1, 1, by simp [hk.neg_pow a]⟩
    have hsymm : ∃ m n : ℕ, a ^ k ^ m = (-a) ^ k ^ n := ⟨1, 1, by simp [hk.neg_pow a]⟩
    have h1iff : (∃ m n : ℕ, (-a) ^ k ^ m = (1 : ZMod p) ^ k ^ n) ↔
        (∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n) :=
      ⟨fun h => orbit_trans p k hsymm h, fun h => orbit_trans p k hbase h⟩
    simp only [thm7color, neg_eq_zero, h1iff]

/-- Merging the first two of four colors into three. -/
private def mergeColor3 (j : Fin 4) : Fin 3 := ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The merge map is surjective. -/
private theorem surjective_mergeColor3 : Function.Surjective mergeColor3 := by
  intro t
  refine ⟨⟨t.val + 1, by have := t.isLt; omega⟩, ?_⟩
  apply Fin.ext
  change t.val + 1 - 1 = t.val
  exact Nat.add_sub_cancel t.val 1

/-- Merging the color of zero with another color class of a four-coloring. -/
private def mergedColor3 (p : ℕ) (c0 : Fin 4) (c : ZMod p → Fin 4) (a : ZMod p) : Fin 3 :=
  mergeColor3 (Equiv.swap c0 0 (c a))

/-- Every exact four-coloring has a rainbow solution. -/
private theorem mem_four_rainbow (p k : ℕ) [Fact p.Prime] :
    4 ∈ {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
      ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} := by
  refine ⟨by decide, fun c hc => ?_⟩
  obtain ⟨b, hcb⟩ := hc ((Equiv.swap (c 0) 0).symm 1)
  have hg10 : mergeColor3 1 = mergeColor3 0 := by decide
  have hbeq : mergedColor3 p (c 0) c b = mergedColor3 p (c 0) c 0 := by
    simp only [mergedColor3]
    rw [hcb, Equiv.apply_symm_apply, Equiv.swap_apply_left, hg10]
  have hb0 : b ≠ 0 := by
    intro hb0
    apply (by decide : (0 : Fin 4) ≠ 1)
    have h2 : Equiv.swap (c 0) 0 (c b) = 1 := by rw [hcb, Equiv.apply_symm_apply]
    rw [hb0] at h2
    rwa [Equiv.swap_apply_left] at h2
  have hcbar : Function.Surjective (mergedColor3 p (c 0) c) :=
    surjective_mergeColor3.comp ((Equiv.surjective (Equiv.swap (c 0) 0)).comp hc)
  have hnotrf : ¬ ∀ x y z : ZMod p, x - y = z ^ k →
      ¬ (mergedColor3 p (c 0) c x ≠ mergedColor3 p (c 0) c y ∧
        mergedColor3 p (c 0) c y ≠ mergedColor3 p (c 0) c z ∧
        mergedColor3 p (c 0) c x ≠ mergedColor3 p (c 0) c z) := fun hrf =>
    hb0 (eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k _ hcbar hrf b hbeq)
  have htriple : ∃ x y z : ZMod p, x - y = z ^ k ∧
      (mergedColor3 p (c 0) c x ≠ mergedColor3 p (c 0) c y ∧
        mergedColor3 p (c 0) c y ≠ mergedColor3 p (c 0) c z ∧
        mergedColor3 p (c 0) c x ≠ mergedColor3 p (c 0) c z) := by
    by_contra hnex
    apply hnotrf
    intro x y z hsol hdist
    exact hnex ⟨x, y, z, hsol, hdist.1, hdist.2.1, hdist.2.2⟩
  obtain ⟨x, y, z, hsol, h1, h2, h3⟩ := htriple
  have lift : ∀ {u v : ZMod p}, mergedColor3 p (c 0) c u ≠ mergedColor3 p (c 0) c v →
      c u ≠ c v := by
    intro u v h hcon
    apply h
    simp only [mergedColor3]
    rw [hcon]
  exact ⟨x, y, z, hsol, lift h1, lift h2, lift h3⟩

/-- Exact three-colorings have a rainbow solution when the exponent is zero. -/
private theorem exists_rainbow_powDiff_zero_exp (p : ℕ) [Fact p.Prime] (c : ZMod p → Fin 3)
    (hc : Function.Surjective c) :
    ∃ x y z : ZMod p, x - y = z ^ (0 : ℕ) ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hconsec : ∃ x : ZMod p, c (x + 1) ≠ c x := by
    by_contra hnex
    have heq : ∀ x : ZMod p, c (x + 1) = c x := by
      intro x
      by_contra h
      exact hnex ⟨x, h⟩
    have hcast : ∀ n : ℕ, c (n : ZMod p) = c 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := heq (n : ZMod p)
        simpa using hstep.trans ih
    have hconst : ∀ a : ZMod p, c a = c 0 := by
      intro a
      have hval := hcast a.val
      rwa [ZMod.natCast_zmod_val] at hval
    obtain ⟨a0, ha0⟩ := hc 0
    obtain ⟨a1, ha1⟩ := hc 1
    have h01 : (0 : Fin 3) = 1 := by rw [← ha0, ← ha1, hconst a0, hconst a1]
    exact (by decide : (0 : Fin 3) ≠ 1) h01
  obtain ⟨x, hx⟩ := hconsec
  have hlt : ({c (x + 1), c x} : Finset (Fin 3)).card <
      (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_pair hx]
    simp
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {c (x + 1), c x})
    (t := Finset.univ) hlt
  obtain ⟨z, hz⟩ := hc i
  refine ⟨x + 1, x, z, ?_, hx, ?_, ?_⟩
  · rw [add_sub_cancel_left, pow_zero]
  · intro hcon
    exact hi (by rw [← hz, ← hcon]; simp)
  · intro hcon
    exact hi (by rw [← hz, ← hcon]; simp)

/-- **Rainbow number of the power-difference equation modulo a prime, even exponent.** Let $p$ be
a prime and $k$ an even natural number. A coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors is
exact if it uses every color, and a solution of $x - y = z^k$ in $\mathbb{Z}/p\mathbb{Z}$ is
rainbow if $x$, $y$ and $z$ receive pairwise distinct colors. Then the least $r \ge 3$ such that
every exact coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors has a rainbow solution of
$x - y = z^k$ is $3$ if every prime factor of $p - 1$ divides $k$, and $4$ otherwise.

The bound $r \ge 3$ is part of the definition: a rainbow solution needs three colors, and for
$r = 0$ the condition would hold vacuously, as $\mathbb{Z}/p\mathbb{Z}$ has no coloring with no
colors.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 7
(`integers-2024-A105-thm-7`). -/
public theorem rainbowNumber_powDiff_of_even (p k : ℕ) [Fact p.Prime] (hk : Even k) :
    ((∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3) ∧
    (¬ (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4)
    := by
  have h4 : 4 ∈ {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
      ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} :=
    mem_four_rainbow p k
  by_cases hk0 : k = 0
  · subst hk0
    constructor
    · intro _
      refine IsLeast.csInf_eq ⟨?_, fun r hr => hr.1⟩
      refine ⟨le_rfl, fun c hc => ?_⟩
      exact exists_rainbow_powDiff_zero_exp p c hc
    · intro hncond
      exact absurd (fun q _ _ => Nat.dvd_zero q) hncond
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have heqv : Equivalence (fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) :=
      ⟨fun _ => ⟨0, 0, rfl⟩, fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩, fun h1 h2 => orbit_trans p k h1 h2⟩
    constructor
    · intro hcond
      refine IsLeast.csInf_eq ⟨?_, fun r hr => hr.1⟩
      refine ⟨le_rfl, fun c hc => ?_⟩
      by_contra hnex
      have hrf : ∀ x y z : ZMod p, x - y = z ^ k →
          ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := by
        intro x y z hsol hdist
        exact hnex ⟨x, y, z, hsol, hdist.1, hdist.2.1, hdist.2.2⟩
      have h0 : ∀ a : ZMod p, c a = c 0 → a = 0 := fun a ha =>
        eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k c hc hrf a ha
      have hunit : ∀ a : ZMod p, a ≠ 0 → c a = c 1 := by
        intro a ha
        obtain ⟨m, n, hmn⟩ : ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n := by
          classical
          let r := fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n
          have hcard : Nat.card (Quot r) = 2 :=
            (card_powMap_components_eq_two_iff_of_even p k hk hkpos).mpr hcond
          by_contra hno
          have h01 : Quot.mk r 0 ≠ Quot.mk r 1 := fun h =>
            one_ne_zero (eq_zero_of_orbit p k hkpos (heqv.eqvGen_iff.mp (Quot.eqvGen_exact h)) rfl)
          have h0a : Quot.mk r 0 ≠ Quot.mk r a := fun h =>
            ha (eq_zero_of_orbit p k hkpos (heqv.eqvGen_iff.mp (Quot.eqvGen_exact h)) rfl)
          have h1a : Quot.mk r 1 ≠ Quot.mk r a := fun h =>
            hno (heqv.eqvGen_iff.mp (Quot.eqvGen_exact h.symm))
          have : Finite (Quot r) := Finite.of_surjective (Quot.mk r) Quot.exists_rep
          let _ : Fintype (Quot r) := Fintype.ofFinite _
          have h3 : ({Quot.mk r 0, Quot.mk r 1, Quot.mk r a} : Finset (Quot r)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h0a]),
              Finset.card_insert_of_notMem (by simpa using h1a), Finset.card_singleton]
          have hle :=
            Finset.card_le_univ ({Quot.mk r 0, Quot.mk r 1, Quot.mk r a} : Finset (Quot r))
          rw [h3, ← Nat.card_eq_fintype_card, hcard] at hle
          omega
        have hiter : ∃ m' n' : ℕ, (fun b : ZMod p => b ^ k)^[m'] a =
            (fun b : ZMod p => b ^ k)^[n'] 1 := by
          refine ⟨m, n, ?_⟩
          rw [pow_iterate, pow_iterate]
          exact hmn
        have h0avoid : ∀ b : ZMod p, (∃ m' n' : ℕ, (fun b : ZMod p => b ^ k)^[m'] b =
            (fun b : ZMod p => b ^ k)^[n'] 1) → c b ≠ c 0 := by
          intro b hex hcon
          have hb0 : b = 0 := h0 b hcon
          subst hb0
          obtain ⟨m', n', hmm⟩ := hex
          simp only [pow_iterate, zero_pow (pow_ne_zero m' hkpos.ne'), one_pow] at hmm
          exact one_ne_zero hmm.symm
        have hrf11 : ∀ x y z : ZMod p, x - y = (fun b : ZMod p => b ^ k) z →
            ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := hrf
        exact component_monochromatic_of_rainbowFree p 3 (fun b : ZMod p => b ^ k) c hc
          hrf11 1 h0avoid a 1 hiter ⟨0, 0, rfl⟩
      have himg : ∀ a : ZMod p, c a = c 0 ∨ c a = c 1 := by
        intro a
        by_cases ha : a = 0
        · exact Or.inl (by rw [ha])
        · exact Or.inr (hunit a ha)
      have hlt : ({c 0, c 1} : Finset (Fin 3)).card <
          (Finset.univ : Finset (Fin 3)).card := by
        by_cases h : c 0 = c 1
        · simp [h]
        · rw [Finset.card_pair h]
          simp
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {c 0, c 1})
        (t := Finset.univ) hlt
      obtain ⟨a, ha⟩ := hc i
      rcases himg a with h | h
      · rw [h] at ha
        exact hi (by rw [ha.symm]; simp)
      · rw [h] at ha
        exact hi (by rw [ha.symm]; simp)
    · intro hncond
      have h3not : 3 ∉ {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
          ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} := by
        intro h3mem
        obtain ⟨-, hall⟩ := h3mem
        obtain ⟨a₂, ha₂, h₂⟩ :
            ∃ a : ZMod p, a ≠ 0 ∧ ¬ ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n := by
          classical
          by_contra hno
          have hall : ∀ a : ZMod p, a ≠ 0 → ∃ m n : ℕ, a ^ k ^ m = (1 : ZMod p) ^ k ^ n :=
            fun a ha => by_contra fun h => hno ⟨a, ha, h⟩
          apply hncond
          apply (card_powMap_components_eq_two_iff_of_even p k hk hkpos).mp
          let r := fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n
          have h01 : Quot.mk r 0 ≠ Quot.mk r 1 := fun h =>
            one_ne_zero (eq_zero_of_orbit p k hkpos (heqv.eqvGen_iff.mp (Quot.eqvGen_exact h)) rfl)
          have : Finite (Quot r) := Finite.of_surjective (Quot.mk r) Quot.exists_rep
          let _ : Fintype (Quot r) := Fintype.ofFinite _
          have huniv : (Finset.univ : Finset (Quot r)) = {Quot.mk r 0, Quot.mk r 1} := by
            refine (Finset.eq_univ_of_forall fun Q => ?_).symm
            obtain ⟨b, rfl⟩ := Quot.exists_rep Q
            by_cases hb : b = 0
            · subst hb
              exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Quot.sound (hall b hb)))
          change Nat.card (Quot r) = 2
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_pair h01]
        have hexact := surjective_thm7color p k a₂ ha₂ h₂
        obtain ⟨x, y, z, hsol, h1, h2', h3'⟩ := hall (thm7color p k) hexact
        exact rainbowFree_thm7color p k hk hkpos x y z hsol ⟨h1, h2', h3'⟩
      refine IsLeast.csInf_eq ⟨h4, fun r hr => ?_⟩
      have hle := hr.1
      have hne : r ≠ 3 := fun hcon => h3not (hcon ▸ hr)
      omega

end MetaMathlibExt
