/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNegation
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference
import Mathlib.Algebra.Field.ZMod

/-! # Characterization of rainbow-free colorings for `x - y = z ^ k`

For a prime `p`, an exact coloring of `ZMod p` by three colors is rainbow-free for
`x - y = z ^ k` exactly when zero is alone in its color class, every component of the digraph
`a → a ^ k` is monochromatic, and colors are symmetric under negation.

## Main results

* `MetaMathlibExt.rainbowFree_powDiff_iff`: the characterization above.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings
  and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 5.
-/

namespace MetaMathlibExt

/-- A coloring of `ZMod p` by three colors that is constant cannot be exact. -/
private theorem false_of_const_of_surjective (p : ℕ) (c : ZMod p → Fin 3)
    (hc : Function.Surjective c) (hconst : ∀ a : ZMod p, c a = c 0) : False := by
  obtain ⟨u0, hu0⟩ := hc 0
  obtain ⟨u1, hu1⟩ := hc 1
  have h01 : (0 : Fin 3) = 1 :=
    hu0.symm.trans ((hconst u0).trans ((hconst u1).symm.trans hu1))
  exact absurd h01 (by decide)

/-- For exponent zero, rainbow-freeness and exactness are contradictory: every `z ^ 0` equals
`1`, so consecutive elements share a color and the coloring is constant. -/
private theorem false_of_rainbowFree_powDiff_of_exp_zero (p : ℕ) [Fact p.Prime]
    (c : ZMod p → Fin 3) (hc : Function.Surjective c)
    (hrf : ∀ x y z : ZMod p, x - y = z ^ 0 → ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z)) :
    False := by
  -- Consecutive elements share a color; otherwise a third color gives a rainbow triple.
  have hconsec : ∀ t : ZMod p, c (t + 1) = c t := by
    intro t
    by_contra hne
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := {c (t + 1), c t}) (t := Finset.univ)
      (by simp [Finset.card_pair_eq_two_iff.mpr hne])
    have ⟨hi1, hi2⟩ : i ≠ c (t + 1) ∧ i ≠ c t := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hi
    obtain ⟨z, hz⟩ := hc i
    have hdiff : (t + 1) - t = z ^ 0 := by rw [pow_zero, add_sub_cancel_left]
    exact hrf (t + 1) t z hdiff
      ⟨hne, fun h => hi2.symm (h.trans hz), fun h => hi1.symm (h.trans hz)⟩
  have hcast : ∀ n : ℕ, c (n : ZMod p) = c 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; exact (hconsec _).trans ih
  have hconst : ∀ a : ZMod p, c a = c 0 := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    intro a
    rw [← ZMod.natCast_zmod_val a]
    exact hcast _
  exact false_of_const_of_surjective p c hc hconst

/-- **Rainbow-free colorings of $\mathbb{Z}/p\mathbb{Z}$ for $x - y = z^k$.** Let $p$ be a prime,
$k$ a natural number, and $c$ a coloring of $\mathbb{Z}/p\mathbb{Z}$ by three colors that uses
all three. Then $c$ has no solution of $x - y = z^k$ in $\mathbb{Z}/p\mathbb{Z}$ with $c(x)$,
$c(y)$, $c(z)$ pairwise distinct if and only if the following three conditions hold: $0$ is the
only element of its color class; $c(a) = c(b)$ whenever $a^{k^m} = b^{k^n}$ for some
$m, n \ge 0$, that is, every component of the digraph $a \mapsto a^k$ is monochromatic; and
$c(-a) = c(a)$ for every $a$.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 5
(`integers-2024-A105-thm-5`). -/
public theorem rainbowFree_powDiff_iff
    (p k : ℕ) [Fact p.Prime] (c : ZMod p → Fin 3) (hc : Function.Surjective c) :
    (∀ x y z : ZMod p, x - y = z ^ k → ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z)) ↔
      (∀ a : ZMod p, c a = c 0 → a = 0) ∧
        (∀ a b : ZMod p, (∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) → c a = c b) ∧
        ∀ a : ZMod p, c (-a) = c a
    := by
  constructor
  · intro hrf
    have hzero : ∀ a : ZMod p, c a = c 0 → a = 0 :=
      eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k c hc hrf
    have hneg : ∀ a : ZMod p, c (-a) = c a :=
      color_neg_eq_of_rainbowFree_powDiff p k c hc hrf
    refine ⟨hzero, ?_, hneg⟩
    intro a b hex
    by_cases hk : k = 0
    · subst hk
      exact (false_of_rainbowFree_powDiff_of_exp_zero p c hc hrf).elim
    · by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨m, n, hmn⟩ := hex
        rw [zero_pow (pow_ne_zero m hk)] at hmn
        have hb0 : b = 0 := by
          by_contra hb
          exact pow_ne_zero _ hb hmn.symm
        subst hb0
        rfl
      · -- Components avoiding zero are monochromatic; the component of zero is `{0}`.
        have hiterate (m : ℕ) (x : ZMod p) :
            (fun x : ZMod p => x ^ k)^[m] x = x ^ k ^ m := by
          rw [pow_iterate]
        have hrf' : ∀ x y z : ZMod p, x - y = (fun x : ZMod p => x ^ k) z →
            ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) :=
          fun x y z h => hrf x y z h
        have h0avoid : ∀ x : ZMod p,
            (∃ i j : ℕ, (fun x : ZMod p => x ^ k)^[i] x =
              (fun x : ZMod p => x ^ k)^[j] a) → c x ≠ c 0 := by
          intro x hx hcx
          have hx0 : x = 0 := hzero x hcx
          subst hx0
          obtain ⟨i, j, hij⟩ := hx
          rw [hiterate, hiterate, zero_pow (pow_ne_zero i hk)] at hij
          have ha0' : a = 0 := by
            by_contra ha
            exact pow_ne_zero _ ha hij.symm
          exact ha0 ha0'
        have ha : ∃ i j : ℕ, (fun x : ZMod p => x ^ k)^[i] a =
            (fun x : ZMod p => x ^ k)^[j] a :=
          ⟨0, 0, rfl⟩
        obtain ⟨m, n, hmn⟩ := hex
        have hb : ∃ i j : ℕ, (fun x : ZMod p => x ^ k)^[i] b =
            (fun x : ZMod p => x ^ k)^[j] a := by
          refine ⟨n, m, ?_⟩
          rw [hiterate, hiterate]
          exact hmn.symm
        exact component_monochromatic_of_rainbowFree p 3 (fun x => x ^ k) c hc hrf' a
          h0avoid a b ha hb
  · rintro ⟨hzero, hcomp, hneg⟩
    by_cases hk : k = 0
    · subst hk
      have hconst : ∀ a : ZMod p, c a = c 0 := fun a => hcomp a 0 ⟨1, 1, by simp⟩
      exact False.elim (false_of_const_of_surjective p c hc hconst)
    · intro x y z hxyz hrb
      obtain ⟨hxy, hyz, hxz⟩ := hrb
      -- One of the three colors is the color of zero.
      have hcard : ({c x, c y, c z} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have huniv : ({c x, c y, c z} : Finset (Fin 3)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard]
        simp
      have hmem2 : c 0 ∈ ({c x, c y, c z} : Finset (Fin 3)) := by
        rw [huniv]
        exact Finset.mem_univ _
      have hmem : c 0 = c x ∨ c 0 = c y ∨ c 0 = c z := by
        simpa using hmem2
      have hpow (w : ZMod p) : c (w ^ k) = c w := hcomp (w ^ k) w ⟨0, 1, by simp⟩
      rcases hmem with hx | hy | hz
      · have hx0 : x = 0 := hzero x hx.symm
        subst hx0
        rw [zero_sub] at hxyz
        have hcy : c y = c z := ((hneg y).symm.trans (congrArg c hxyz)).trans (hpow z)
        exact hyz hcy
      · have hy0 : y = 0 := hzero y hy.symm
        subst hy0
        rw [sub_zero] at hxyz
        have hcx : c x = c z := (congrArg c hxyz).trans (hpow z)
        exact hxz hcx
      · have hz0 : z = 0 := hzero z hz.symm
        subst hz0
        rw [zero_pow hk] at hxyz
        have hxy' : x = y := sub_eq_zero.mp hxyz
        exact hxy (congrArg c hxy')

end MetaMathlibExt
