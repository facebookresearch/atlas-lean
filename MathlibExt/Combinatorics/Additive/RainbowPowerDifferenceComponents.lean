/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNegation

/-!
# Power-digraph components and the odd-exponent rainbow number

Let `p` be prime. Zero is isolated for every positive exponent. For positive even `k`, if all
prime divisors of `p - 1` divide `k`, a common iterate sends all units to one. Otherwise a unit
of prime order not dividing `k` has an orbit disjoint from the orbits of zero and one.

For prime `p` and odd `k ≥ 3`, there are exactly three weak components if and only if
`p - 1 = 2 * m` for some `m` whose prime divisors all divide `k`. For odd `p`, the classes of
`0`, `1`, and `-1` are distinct. If they exhaust the components, a generator of the unit group
eventually reaches `1` or `-1`, so `m` divides a power of `k`. Conversely, such an iterate sends
every nonzero vertex to a square root of one. The criterion also covers `p = 2`, where neither
side holds: there are only two vertices, and `p - 1` is odd.

For odd prime `p` and odd `k ≥ 3`, the same three-component criterion determines the rainbow
number for `x - y = z ^ k`. In a rainbow-free exact three-coloring `c`, zero is alone in its
color class, every component is monochromatic, and `c (-a) = c a` for every `a`. If there are
exactly three components, those of `1` and `-1` have the same color, leaving at most two colors
and contradicting exactness. Otherwise, assigning one color to zero, one to the union of the
components of `1` and `-1`, and one to the remaining elements gives a rainbow-free exact
three-coloring. Merging the color of zero with another color in a hypothetical rainbow-free
exact four-coloring would give a rainbow-free exact three-coloring in which zero is not alone,
a contradiction.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Proposition 1.
* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, pp. 1–16, Proposition 2.
* The same article, Theorem 8 (pp. 14–15). The rainbow-number proof uses
  `component_monochromatic_of_rainbowFree` from `RainbowPowerDifference`, and
  `color_neg_eq_of_rainbowFree_powDiff` and
  `eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff` from `RainbowPowerDifferenceNegation`
  for the parts of Theorem 5 used in the source argument.
* Caroline Lucheta, Eli Miller and Clifford Reiter, *Digraphs from Powers Modulo p*, Fibonacci
  Quarterly 34 (1996), 226–239, Corollary 16 (the cycle-vertex count cited in Propositions 1 and 2).
* The three-component proof adapts the quotient and common-iterate arguments of
  `card_powMap_components_eq_two_iff_of_even` in this module
  (`MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents`).
-/

namespace MetaMathlibExt

private def powOrbitSetoid (p k : ℕ) : Setoid (ZMod p) where
  r a b := ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n
  iseqv := by
    refine ⟨fun a => ⟨0, 0, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨m, n, h⟩
      exact ⟨n, m, h.symm⟩
    · rintro a b c ⟨m, n, hab⟩ ⟨i, j, hbc⟩
      refine ⟨m + i, j + n, ?_⟩
      calc
        a ^ k ^ (m + i) = (a ^ k ^ m) ^ k ^ i := by rw [pow_add k, pow_mul]
        _ = (b ^ k ^ n) ^ k ^ i := congrArg (· ^ k ^ i) hab
        _ = (b ^ k ^ i) ^ k ^ n := by rw [← pow_mul, ← pow_mul, mul_comm (k ^ n)]
        _ = (c ^ k ^ j) ^ k ^ n := congrArg (· ^ k ^ n) hbc
        _ = c ^ k ^ (j + n) := by rw [pow_add k, pow_mul]

-- The statement retains the parity hypothesis of Proposition 1; positivity suffices.
set_option linter.unusedVariables false in
/-- **Power digraphs modulo a prime with two components.** Let $p$ be a prime and $k > 0$ an even
natural number, and let $G^k_p$ be the directed graph on $\mathbb{Z}/p\mathbb{Z}$ with an edge
$a \to a^k$ from every vertex $a$. Its (weak) components are the classes of the equivalence
relation "$a^{k^m} = b^{k^n}$ for some natural numbers $m, n$". Then $G^k_p$ has exactly two
components if and only if every prime factor of $p - 1$ divides $k$.

In the source, writing the prime factorization of $k$ as
$k = 2^{\alpha_0} q_1^{\alpha_1} \cdots q_\ell^{\alpha_\ell}$ with distinct odd primes
$q_1, \dots, q_\ell$, the condition reads
$p - 1 = 2^{\beta_0} q_1^{\beta_1} \cdots q_\ell^{\beta_\ell}$ with all $\beta_i \ge 0$.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Proposition 1
(`integers-2024-A105-prop-1`). -/
public theorem card_powMap_components_eq_two_iff_of_even
    (p k : ℕ) [Fact p.Prime] (hk : Even k) (hk0 : 0 < k) :
    Nat.card (Quot fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) = 2 ↔
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k := by
  classical
  let R := powOrbitSetoid p k
  let cls : ZMod p → Quotient R := Quotient.mk R
  change Nat.card (Quotient R) = 2 ↔ _
  have hzero {a : ZMod p} (ha : a ≠ 0) : cls a ≠ cls 0 := by
    intro h
    obtain ⟨m, n, heq⟩ := Quotient.exact h
    exact pow_ne_zero (k ^ m) ha (heq.trans (zero_pow (pow_ne_zero n hk0.ne')))
  rw [Nat.card_eq_two_iff' (cls 0)]
  constructor
  · rintro ⟨C, _, hC⟩ q hq hqdiv
    have hdiv : q ∣ Fintype.card (ZMod p)ˣ := by
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
    -- In the cyclic group of units, a prime divisor of the group order occurs as an order.
    let S := Finset.univ.filter fun u : (ZMod p)ˣ => orderOf u = q
    have hS : S.card = q.totient := IsCyclic.card_orderOf_eq_totient hdiv
    have hSpos : 0 < S.card := by
      rw [hS, Nat.totient_prime hq]
      exact Nat.sub_pos_of_lt hq.one_lt
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hSpos
    have huorder : orderOf u = q := (Finset.mem_filter.mp hu).2
    have heq : cls (u : ZMod p) = cls 1 :=
      (hC _ (hzero (Units.ne_zero u))).trans (hC _ (hzero one_ne_zero)).symm
    obtain ⟨m, n, hmn⟩ := Quotient.exact heq
    have hm : (u : ZMod p) ^ k ^ m = 1 := hmn.trans (one_pow _)
    have hdivpow := orderOf_dvd_of_pow_eq_one hm
    rw [orderOf_units, huorder] at hdivpow
    exact hq.dvd_of_dvd_pow hdivpow
  · intro h
    have hp : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
    have hpow : p - 1 ∣ k ^ (p - 1) := (Nat.dvd_pow_self_iff hp hk0.ne').mpr (by
      intro q hq
      rw [Nat.mem_primeFactors_of_ne_zero hp] at hq
      exact (Nat.mem_primeFactors_of_ne_zero hk0.ne').mpr ⟨hq.1, h q hq.1 hq.2⟩)
    refine ⟨cls 1, hzero one_ne_zero, fun C hC => ?_⟩
    obtain ⟨a, rfl⟩ := Quotient.exists_rep C
    have ha : a ≠ 0 := fun h => hC (congrArg cls h)
    have hau : a ^ k ^ (p - 1) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((ZMod.orderOf_dvd_card_sub_one ha).trans hpow)
    exact Quotient.sound ⟨p - 1, 0, hau.trans (one_pow _).symm⟩

-- Zero and the two signs give three distinct components. They exhaust the quotient exactly
-- when every nonzero element has a power iterate whose square is one.
private theorem card_powOrbitSetoid_eq_three_iff {p k : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hk : Odd k) (hk0 : k ≠ 0) :
    Nat.card (Quotient (powOrbitSetoid p k)) = 3 ↔
      ∀ a : ZMod p, a = 0 ∨ ∃ i : ℕ, (a ^ k ^ i) ^ 2 = 1 := by
  classical
  let R := powOrbitSetoid p k
  let cls : ZMod p → Quotient R := Quotient.mk R
  have hzero {a : ZMod p} (ha : a ≠ 0) : cls a ≠ cls 0 := by
    intro h
    obtain ⟨i, j, e⟩ := Quotient.exact h
    exact pow_ne_zero (k ^ i) ha (e.trans (zero_pow (pow_ne_zero j hk0)))
  have hneg (i : ℕ) : (-1 : ZMod p) ^ k ^ i = -1 := (hk.pow (n := i)).neg_one_pow
  have h1neg : cls 1 ≠ cls (-1) := by
    intro h
    obtain ⟨i, j, e⟩ := Quotient.exact h
    exact ((ZMod.neg_one_eq_one_iff.mp ((hneg j).symm.trans (e.symm.trans (one_pow _)))).elim
      (Fact.out : p.Prime).ne_one hp)
  have h01 : cls 0 ≠ cls 1 := (hzero one_ne_zero).symm
  have h0neg : cls 0 ≠ cls (-1) := (hzero (neg_ne_zero.mpr one_ne_zero)).symm
  let reps : Finset (Quotient R) := {cls 0, cls 1, cls (-1)}
  have hreps : reps.card = 3 := by
    change ({cls 0, cls 1, cls (-1)} : Finset (Quotient R)).card = 3
    rw [Finset.card_insert_of_notMem (by simp [h01, h0neg]),
      Finset.card_insert_of_notMem (by simpa using h1neg), Finset.card_singleton]
  let _ : Fintype (Quotient R) := Fintype.ofFinite _
  change Nat.card (Quotient R) = 3 ↔ _
  rw [Nat.card_eq_fintype_card, ← hreps, eq_comm, Finset.card_eq_iff_eq_univ]
  have hmem (a : ZMod p) : cls a ∈ reps ↔ a = 0 ∨ ∃ i : ℕ, (a ^ k ^ i) ^ 2 = 1 := by
    simp only [reps, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (not_ne_iff.mp fun ha => hzero ha h)
      · obtain ⟨i, j, e⟩ := Quotient.exact h
        exact Or.inr ⟨i, by rw [e, one_pow, one_pow]⟩
      · obtain ⟨i, j, e⟩ := Quotient.exact h
        exact Or.inr ⟨i, by rw [e, hneg]; simp⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact Or.inl rfl
      · rcases sq_eq_one_iff.mp hi with h | h
        · exact Or.inr (Or.inl (Quotient.sound ⟨i, 0, h.trans (one_pow _).symm⟩))
        · exact Or.inr (Or.inr (Quotient.sound ⟨i, 0, h.trans (hneg 0).symm⟩))
  constructor
  · intro h a
    exact (hmem a).mp (h ▸ Finset.mem_univ _)
  · intro h
    exact Finset.eq_univ_of_forall fun Q => by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep Q
      exact (hmem a).mpr (h a)

/-- **Power digraphs modulo a prime with three components.** Let $p$ be a prime and $k \ge 3$ an
odd natural number, and let $G^k_p$ be the directed graph on $\mathbb{Z}/p\mathbb{Z}$ with an edge
$a \to a^k$ from every vertex $a$. Its (weak) components are the classes of the equivalence
relation "$a^{k^m} = b^{k^n}$ for some natural numbers $m, n$". Then $G^k_p$ has exactly three
components if and only if $p - 1 = 2m$ for some natural number $m$ every prime factor of which
divides $k$.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Proposition 2
(`integers-2024-A105-prop-2`). -/
public theorem card_powMap_components_eq_three_iff_of_odd
    (p k : ℕ) [Fact p.Prime] (hk : Odd k) (hk3 : 3 ≤ k) :
    Nat.card (Quot fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) = 3 ↔
      ∃ m : ℕ, p - 1 = 2 * m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∣ k := by
  classical
  let R := powOrbitSetoid p k
  let cls : ZMod p → Quotient R := Quotient.mk R
  have hsurj : Function.Surjective cls := Quotient.exists_rep
  change Nat.card (Quotient R) = 3 ↔ _
  by_cases hp2 : p = 2
  · subst p
    have hle := Nat.card_le_card_of_surjective cls hsurj
    rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hle
    exact iff_of_false (by omega) (by rintro ⟨m, hm, _⟩; omega)
  have hp := (Fact.out : p.Prime)
  have hk0 : k ≠ 0 := by omega
  obtain ⟨m, hm⟩ := hp.even_sub_one hp2
  have hpm : p - 1 = 2 * m := hm.trans (two_mul m).symm
  have hm0 : m ≠ 0 := by have := hp.one_lt; omega
  rw [card_powOrbitSetoid_eq_three_iff hp2 hk hk0]
  constructor
  · intro h
    -- A generator has full order, so reaching either sign forces `m` to divide an iterate exponent.
    obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    have huorder : orderOf (u : ZMod p) = p - 1 := by
      rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    obtain ⟨i, hsq⟩ := (h (u : ZMod p)).resolve_left (Units.ne_zero u)
    rw [← pow_mul, mul_comm (k ^ i) 2] at hsq
    have hd := orderOf_dvd_of_pow_eq_one hsq
    rw [huorder, hpm] at hd
    have hdiv := Nat.dvd_of_mul_dvd_mul_left Nat.two_pos hd
    exact ⟨m, hpm, fun q hq hqm => hq.dvd_of_dvd_pow (hqm.trans hdiv)⟩
  · rintro ⟨n, hn, hall⟩
    have heq : n = m := by omega
    subst n
    have hpow : m ∣ k ^ m := (Nat.dvd_pow_self_iff hm0 hk0).mpr (by
      intro q hq
      rw [Nat.mem_primeFactors_of_ne_zero hm0] at hq
      exact (Nat.mem_primeFactors_of_ne_zero hk0).mpr ⟨hq.1, hall q hq.1 hq.2⟩)
    intro a
    by_cases ha : a = 0
    · exact Or.inl ha
    refine Or.inr ⟨m, ?_⟩
    rw [← pow_mul, mul_comm (k ^ m) 2, ← orderOf_dvd_iff_pow_eq_one]
    exact (ZMod.orderOf_dvd_card_sub_one ha).trans (hpm.symm ▸ Nat.mul_dvd_mul_left 2 hpow)

/-- **Rainbow number of the power-difference equation modulo a prime, odd exponent.** Let $p$ be
an odd prime and $k \ge 3$ an odd natural number. A coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$
colors is exact if it uses every color, and a solution of $x - y = z^k$ in $\mathbb{Z}/p\mathbb{Z}$
is rainbow if $x$, $y$ and $z$ receive pairwise distinct colors. Then the least $r \ge 3$ such
that every exact coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors has a rainbow solution of
$x - y = z^k$ is $3$ if $p - 1 = 2m$ for a natural number $m$ all of whose prime factors divide
$k$, and $4$ otherwise.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 8
(`integers-2024-A105-thm-8`). -/
public theorem rainbowNumber_powDiff_of_odd (p k : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hk : Odd k) (hk3 : 3 ≤ k) :
    ((∃ m : ℕ, p - 1 = 2 * m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3) ∧
    (¬ (∃ m : ℕ, p - 1 = 2 * m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4) := by
  classical
  let S : Set ℕ := {r | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
    ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z}
  change (_ → sInf S = 3) ∧ (_ → sInf S = 4)
  have hk0 : k ≠ 0 := by omega
  let good (a : ZMod p) : Prop := ∃ i : ℕ, (a ^ k ^ i) ^ 2 = 1
  have hcriterion : (∀ a : ZMod p, a = 0 ∨ good a) ↔
      ∃ m : ℕ, p - 1 = 2 * m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ∣ k :=
    (card_powOrbitSetoid_eq_three_iff hp hk hk0).symm.trans
      (card_powMap_components_eq_three_iff_of_odd p k hk hk3)
  constructor
  · intro h
    refine IsLeast.csInf_eq ⟨⟨le_rfl, fun c hc => ?_⟩, fun n hn => hn.1⟩
    by_contra hbad
    have hrf (x y z : ZMod p) (hsol : x - y = z ^ k) :
        ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) :=
      fun hne => hbad ⟨x, y, z, hsol, hne⟩
    have hzero := eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k c hc hrf
    have hneg := color_neg_eq_of_rainbowFree_powDiff p k c hc hrf
    let f (a : ZMod p) := a ^ k
    have hiter (a : ZMod p) (i : ℕ) : f^[i] a = a ^ k ^ i :=
      congrFun (pow_iterate (M := ZMod p) k i) a
    have hmono (a b : ZMod p) (hb : b ≠ 0) (i : ℕ) (hi : a ^ k ^ i = b) : c a = c b := by
      refine component_monochromatic_of_rainbowFree p 3 f c hc hrf b ?_ a b
        ⟨i, 0, by simpa only [hiter, pow_zero, pow_one] using hi⟩ ⟨0, 0, rfl⟩
      rintro u ⟨j, l, e⟩ hu
      have hu0 := hzero u hu
      rw [hiter, hiter, hu0, zero_pow (pow_ne_zero j hk0)] at e
      exact pow_ne_zero _ hb e.symm
    have htwo (a : ZMod p) : c a = c 0 ∨ c a = c 1 := by
      rcases hcriterion.mpr h a with rfl | ⟨i, hi⟩
      · exact Or.inl rfl
      · apply Or.inr
        rcases sq_eq_one_iff.mp hi with hOne | hNeg
        · exact hmono a 1 one_ne_zero i hOne
        · exact (hmono a (-1) (neg_ne_zero.mpr one_ne_zero) i hNeg).trans (hneg 1)
    have hthird : ∀ a b : Fin 3, ∃ e : Fin 3, e ≠ a ∧ e ≠ b := by decide
    obtain ⟨e, he0, he1⟩ := hthird (c 0) (c 1)
    obtain ⟨a, ha⟩ := hc e
    exact (htwo a).elim (fun h => he0 (ha.symm.trans h)) (fun h => he1 (ha.symm.trans h))
  · intro h
    -- Merge the color of zero with a different color. Exactness preserves both witnesses.
    have h4 : 4 ∈ S := by
      refine ⟨by decide, fun c hc => ?_⟩
      by_contra hbad
      let e := Equiv.swap (c 0) (0 : Fin 4)
      let g (i : Fin 4) : Fin 3 := if h : i.val < 3 then ⟨i.val, h⟩ else 0
      have hg : Function.Surjective g := fun i => ⟨i.castSucc, by simp [g, i.isLt]⟩
      let d (a : ZMod p) : Fin 3 := g (e (c a))
      have hd : Function.Surjective d := hg.comp (e.surjective.comp hc)
      have hrf (x y z : ZMod p) (hsol : x - y = z ^ k) :
          ¬ (d x ≠ d y ∧ d y ≠ d z ∧ d x ≠ d z) := by
        rintro ⟨hxy, hyz, hxz⟩
        exact hbad ⟨x, y, z, hsol, fun h => hxy (congrArg (g ∘ e) h),
          fun h => hyz (congrArg (g ∘ e) h), fun h => hxz (congrArg (g ∘ e) h)⟩
      obtain ⟨a, ha⟩ := hc (e.symm 3)
      have hae : e (c a) = 3 := by rw [ha, e.apply_symm_apply]
      have h0e : e (c 0) = 0 := Equiv.swap_apply_left _ _
      have ha0 : a = 0 := eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k d hd hrf a
        (by simp only [d, hae, h0e]; decide)
      rw [ha0, h0e] at hae
      exact (by decide : (0 : Fin 4) ≠ 3) hae
    -- When the three components do not exhaust the field, their complement supplies a color.
    have h3 : 3 ∉ S := by
      intro hmem
      obtain ⟨a, ha⟩ := not_forall.mp (fun hall => h (hcriterion.mp hall))
      have ha0 : a ≠ 0 := fun he => ha (Or.inl he)
      have hag : ¬ good a := fun he => ha (Or.inr he)
      let c (x : ZMod p) : Fin 3 := if x = 0 then 0 else if good x then 1 else 2
      have hc0 : c 0 = 0 := by simp [c]
      have hc1 : c 1 = 1 := by simp [c, show good 1 from ⟨0, by simp⟩]
      have hca : c a = 2 := by simp [c, ha0, hag]
      have hc : Function.Surjective c := by
        intro i
        have hcases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases hcases i with rfl | rfl | rfl
        · exact ⟨0, hc0⟩
        · exact ⟨1, hc1⟩
        · exact ⟨a, hca⟩
      have hnegpow (x : ZMod p) (i : ℕ) : (-x) ^ k ^ i = -(x ^ k ^ i) :=
        (hk.pow (n := i)).neg_pow x
      have hneg (x : ZMod p) : c (-x) = c x := by
        simp only [c, neg_eq_zero, good, hnegpow, neg_sq]
      have hpow (x : ZMod p) : c (x ^ k) = c x := by
        by_cases hx : x = 0
        · rw [hx, zero_pow hk0]
        have hstep (i : ℕ) : ((x ^ k) ^ k ^ i) ^ 2 = (x ^ k ^ (i + 1)) ^ 2 := by
          rw [← pow_mul x k, pow_succ' k i]
        have hgood : good (x ^ k) ↔ good x := by
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨i + 1, (hstep i).symm.trans hi⟩
          · rintro ⟨i, hi⟩
            cases i with
            | zero =>
              have hsq : x ^ 2 = 1 := by simpa only [pow_zero, pow_one] using hi
              refine ⟨0, ?_⟩
              rw [pow_zero, pow_one, ← pow_mul, mul_comm k 2, pow_mul, hsq, one_pow]
            | succ i => exact ⟨i, (hstep i).trans hi⟩
        simp only [c, ite_eq_right hx, ite_eq_right (pow_ne_zero _ hx), hgood]
      obtain ⟨x, y, z, hsol, hxy, hyz, hxz⟩ := hmem.2 c hc
      by_cases hz : z = 0
      · apply hxy
        rw [hz, zero_pow hk0] at hsol
        exact congrArg c (sub_eq_zero.mp hsol)
      by_cases hx : x = 0
      · apply hyz
        rw [hx, zero_sub, neg_eq_iff_eq_neg] at hsol
        rw [hsol, hneg, hpow]
      by_cases hy : y = 0
      · apply hxz
        rw [hy, sub_zero] at hsol
        rw [hsol, hpow]
      by_cases gx : good x <;> by_cases gy : good y <;> by_cases gz : good z <;>
        simp [c, hx, hy, hz, gx, gy, gz] at hxy hyz hxz
    refine IsLeast.csInf_eq ⟨h4, ?_⟩
    intro n hn
    have hle := hn.1
    by_contra! hlt
    have he : n = 3 := by omega
    exact h3 (he ▸ hn)

end MetaMathlibExt
