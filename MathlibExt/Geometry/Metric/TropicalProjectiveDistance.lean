/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Tropical distance between finite coordinate vectors

A bound on every difference of two coordinate differences is precisely a bound on
projective tropical distance. In particular, a linear map is controlled by the Euclidean
norms of differences between its rows, not by the sum of the norms of two separate rows.
-/

@[expose] public section

namespace TropicalProjective

/-- On a nonempty finite coordinate set `s`, the tropical distance between representatives
`x` and `y` is the maximum of `x i - y i` minus its minimum over `i ∈ s`.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Definition 7. -/
noncomputable def distance {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ) : ℝ :=
  s.sup' hs (fun i => x i - y i) - s.inf' hs (fun i => x i - y i)

/-- For a nonempty finite coordinate set `s`, tropical distance is at most `r` if and only
if every ordered contrast of two coordinate differences is at most `r`.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Definition 7. -/
theorem distance_le_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x y : ι → ℝ} {r : ℝ} :
    distance s hs x y ≤ r ↔ ∀ i ∈ s, ∀ j ∈ s, (x i - y i) - (x j - y j) ≤ r := by
  let f := fun i => x i - y i
  change s.sup' hs f - s.inf' hs f ≤ r ↔ _
  constructor
  · intro h i hi j hj
    have h₁ := Finset.le_sup' f hi
    have h₂ := Finset.inf'_le f hj
    change f i - f j ≤ r
    linarith
  · intro h
    apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le hs f
    intro i hi
    have hl : f i - r ≤ s.inf' hs f := Finset.le_inf' hs f fun j hj => by
      have hh : f i - f j ≤ r := h i hi j hj
      linarith
    linarith

/-- Translating either representative by a constant does not affect tropical distance on
any nonempty finite coordinate set.

Sources: Monod, Lin, Yoshida and Kang, arXiv:1805.12400v8, Definition 7. -/
theorem distance_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x y : ι → ℝ) (a b : ℝ) :
    distance s hs (fun i => x i + a) (fun i => y i + b) = distance s hs x y := by
  apply le_antisymm <;> apply (distance_le_iff hs).2 <;> intro i hi j hj
  · have h := (distance_le_iff hs).1 (le_refl (distance s hs x y)) i hi j hj
    linarith
  · have h := (distance_le_iff hs).1
      (le_refl (distance s hs (fun i => x i + a) (fun i => y i + b))) i hi j hj
    linarith

/-- For two subsets `a` and `b` of a finite set of Euclidean coordinates, the contrast
between their coordinate sums on `v` is at most `√|a △ b|` times its Euclidean norm.
Only entries belonging to exactly one subset contribute to the contrast.

Sources: derived here by Cauchy–Schwarz from the path-sum argument of Monod, Lin, Yoshida
and Kang, arXiv:1805.12400v8, proof of Theorem 11. -/
theorem sum_sub_sum_le {E : Type*} [Fintype E] [DecidableEq E] (a b : Finset E) (v : E → ℝ) :
    ∑ e ∈ a, v e - ∑ e ∈ b, v e ≤
      √((a \ b ∪ (b \ a)).card : ℝ) * √(∑ e, v e ^ 2) := by
  let c := fun e => (if e ∈ a then (1 : ℝ) else 0) - (if e ∈ b then 1 else 0)
  have he (e : E) : c e ^ 2 = if e ∈ a \ b ∪ (b \ a) then 1 else 0 := by
    by_cases ha : e ∈ a <;> by_cases hb : e ∈ b <;> simp [c, ha, hb]
  have hd : ∑ e, c e * v e = ∑ e ∈ a, v e - ∑ e ∈ b, v e := by
    simp [c, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_mem]
  have hc : ∑ e, c e ^ 2 = ((a \ b ∪ (b \ a)).card : ℝ) := by
    simp_rw [he]
    generalize a \ b ∪ (b \ a) = t
    simp
  simpa only [hd, hc] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ c v

end TropicalProjective
