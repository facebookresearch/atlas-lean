/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Rat.Floor

/-!
# Babai's nearest-plane algorithm

Starting from a finite ordered linearly independent family in a real inner product space and a
real target, Babai's backward sweep subtracts integer multiples of the original basis vectors
from the residual. It rounds using the **unnormalized** Gram–Schmidt vectors, the same vectors
that are normalized to give the columns of the Gram–Schmidt QR factor. For Euclidean inputs
with integer basis coordinates and a rational target, the unnormalized Gram–Schmidt recurrence
and the sweep use only rational operations and integer rounding; no square roots are needed.

We formalize the backward sweep, not the preceding LLL reduction or the approximation factor.
No reducedness or spanning assumption on the family in the ambient space is needed for the
integer-span and coordinate guarantees.

## References

* L. Babai, *On Lovász’ lattice reduction and the nearest lattice point problem*,
  Combinatorica **6** (1), 1986, pp. 1–13.
* Oded Regev, *Lattices in Computer Science*, Lecture 3, *CVP Algorithm*, scribed by
  Eyal Kaplan (Tel Aviv University, Fall 2004), §1, step 2 and the coordinate description.
* The diagonal inner-product calculation extends the argument in
  `MathlibExt.LinearAlgebra.Matrix.QR.inner_gramSchmidt_self_eq` from matrix columns to an
  arbitrary real inner product space.
-/

@[expose] public section

open InnerProductSpace

namespace Cslib.Algorithms.NumericalLinearAlgebra.Babai

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **Babai's nearest-plane algorithm** (Regev, *CVP Algorithm*, §1, step 2).
Given an ordered family `b : Fin n → E` in a real inner product space, set `v j` to its
unnormalized Gram–Schmidt vector and start with `r = t`. For `j` in decreasing order, set
`c = round (⟪r, v j⟫ / ⟪v j, v j⟫)` and replace `r` by `r - (c : ℝ) • b j`.
Return `t - r`. Half-integer ties round toward positive infinity. With no vectors the
result is zero; a zero Gram–Schmidt vector gives quotient zero (Lean's division by zero)
and leaves the residual unchanged. The lattice guarantee is for a linearly independent family.
-/
noncomputable def babaiNearestPlane (b : Fin n → E) (t : E) : E :=
  let v := gramSchmidt ℝ b
  t - (List.finRange n).foldr (fun j r => r - (round (⟪r, v j⟫ / ⟪v j, v j⟫) : ℝ) • b j) t

/-- **Accumulating the output instead of the residual.** For a finite ordered family in a real
inner product space, start at the zero lattice vector and add each rounded multiple to the
current output `y`, taking the residual to be `t - y`. This gives the same result as the
nearest-plane sweep, with the same division and rounding conventions. -/
theorem babaiNearestPlane_eq_foldr (b : Fin n → E) (t : E) :
    babaiNearestPlane b t = (List.finRange n).foldr
      (fun j y => y + (round (⟪t - y, gramSchmidt ℝ b j⟫ /
          ⟪gramSchmidt ℝ b j, gramSchmidt ℝ b j⟫) : ℝ) • b j) 0 := by
  unfold babaiNearestPlane
  induction List.finRange n with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldr_cons, ← ih, sub_sub_cancel, sub_sub_eq_add_sub, add_sub_right_comm]

private lemma inner_sub_round_smul_le (b : Fin n → E) (hb : LinearIndependent ℝ b)
    (j : Fin n) (r : E) :
    let v := gramSchmidt ℝ b j
    |⟪v, r - (round (⟪r, v⟫ / ⟪v, v⟫) : ℝ) • b j⟫| ≤ ‖v‖ ^ 2 / 2 := by
  let v := gramSchmidt ℝ b j
  have hdiag : ⟪v, b j⟫ = ⟪v, v⟫ := by
    conv_lhs => rw [gramSchmidt_def'' ℝ b j]
    rw [inner_add_right, inner_sum, add_eq_left]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hi).ne', mul_zero]
  have hv : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr (gramSchmidt_ne_zero j hb)
  change |⟪v, r - (round (⟪r, v⟫ / ⟪v, v⟫) : ℝ) • b j⟫| ≤ ‖v‖ ^ 2 / 2
  rw [inner_sub_right, real_inner_smul_right, hdiag, real_inner_comm v r,
    ← real_inner_self_eq_norm_sq]
  calc
    |⟪v, r⟫ - (round (⟪v, r⟫ / ⟪v, v⟫) : ℝ) * ⟪v, v⟫| =
        |(⟪v, r⟫ / ⟪v, v⟫ - round (⟪v, r⟫ / ⟪v, v⟫)) * ⟪v, v⟫| := by
          rw [sub_mul, div_mul_cancel₀ _ hv.ne']
    _ = |⟪v, r⟫ / ⟪v, v⟫ - round (⟪v, r⟫ / ⟪v, v⟫)| * ⟪v, v⟫ := by
          rw [abs_mul, abs_of_pos hv]
    _ ≤ 1 / 2 * ⟪v, v⟫ := mul_le_mul_of_nonneg_right (abs_sub_round _) hv.le
    _ = ⟪v, v⟫ / 2 := by ring

/-- **Nearest-plane guarantee** (Regev, *CVP Algorithm*, §1, coordinate description).
If the finite ordered family `b` is linearly independent in a real inner product space,
the output `y` for any target `t` is in the integer span of `b`. For every unnormalized
Gram–Schmidt vector `v j`, it satisfies `|⟪v j, t - y⟫| ≤ ‖v j‖² / 2`. -/
theorem babaiNearestPlane_spec (b : Fin n → E) (hb : LinearIndependent ℝ b) (t : E) :
    babaiNearestPlane b t ∈ Submodule.span ℤ (Set.range b) ∧
      ∀ j, |⟪gramSchmidt ℝ b j, t - babaiNearestPlane b t⟫| ≤ ‖gramSchmidt ℝ b j‖ ^ 2 / 2 := by
  let v := gramSchmidt ℝ b
  let step := fun j r => r - (round (⟪r, v j⟫ / ⟪v j, v j⟫) : ℝ) • b j
  have sweep (js : List (Fin n)) (hjs : js.Pairwise (· < ·)) :
      t - js.foldr step t ∈ Submodule.span ℤ (Set.range b) ∧
        ∀ j ∈ js, |⟪v j, js.foldr step t⟫| ≤ ‖v j‖ ^ 2 / 2 := by
    induction js with
    | nil => simp
    | cons i is ih =>
      obtain ⟨hi, hs⟩ := List.pairwise_cons.mp hjs
      obtain ⟨hspan, hbound⟩ := ih hs
      let r := is.foldr step t
      let c := round (⟪r, v i⟫ / ⟪v i, v i⟫)
      simp only [List.foldr_cons]
      change t - (r - (c : ℝ) • b i) ∈ Submodule.span ℤ (Set.range b) ∧
        ∀ j ∈ i :: is, |⟪v j, r - (c : ℝ) • b i⟫| ≤ ‖v j‖ ^ 2 / 2
      constructor
      · rw [sub_sub_eq_add_sub, add_sub_right_comm, Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.add_mem _ hspan (Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩))
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact inner_sub_round_smul_le b hb j r
        · rw [inner_sub_right, real_inner_smul_right, gramSchmidt_inv_triangular ℝ b (hi j hj),
            mul_zero, sub_zero]
          exact hbound j hj
  have horder : (List.finRange n).Pairwise (· < ·) := by
    rw [← List.ofFn_id, List.pairwise_ofFn]
    exact fun _ _ hij => hij
  obtain ⟨hspan, hcoord⟩ := sweep (List.finRange n) horder
  refine ⟨hspan, fun j => ?_⟩
  unfold babaiNearestPlane
  rw [sub_sub_cancel]
  exact hcoord j (List.mem_finRange j)

open scoped Matrix

-- Only used to witness the rational recurrence in the public comparison theorem.
private def ratGramSchmidt {ι : Type*} [Fintype ι] (b : Fin n → ι → ℚ) (j : Fin n) : ι → ℚ :=
  b j - ∑ i : {i : Fin n // i < j},
    let w := ratGramSchmidt b i
    ((w ⬝ᵥ b j) / (w ⬝ᵥ w)) • w
termination_by j
decreasing_by exact i.property

/-- **Exact rational evaluation of nearest plane.** For a finite family with rational
coordinates and a rational target in finite-dimensional Euclidean space, unnormalized
Gram–Schmidt can be computed by the displayed rational dot-product recurrence. Using these
vectors, a sweep in rational coordinates followed by casting to the reals gives the real
nearest-plane output. This includes integer-coordinate bases and uses the same ties-up
rounding and zero-denominator convention as the real sweep. -/
theorem babaiNearestPlane_eq_rat {ι : Type*} [Fintype ι] (b : Fin n → ι → ℚ) (t : ι → ℚ) :
    ∃ v : Fin n → ι → ℚ,
      (∀ j, v j = b j - ∑ i ∈ Finset.Iio j, ((v i ⬝ᵥ b j) / (v i ⬝ᵥ v i)) • v i) ∧
      babaiNearestPlane (fun j => WithLp.toLp 2 (fun a => (b j a : ℝ)))
          (WithLp.toLp 2 (fun a => (t a : ℝ))) =
        WithLp.toLp 2 (fun a => ((t - (List.finRange n).foldr
          (fun j r => r - (round ((r ⬝ᵥ v j) / (v j ⬝ᵥ v j)) : ℚ) • b j) t) a : ℝ)) := by
  let e : (ι → ℚ) → EuclideanSpace ℝ ι := fun u => WithLp.toLp 2 (fun a => (u a : ℝ))
  let v := ratGramSchmidt b
  have hrec (j : Fin n) : v j = b j - ∑ i ∈ Finset.Iio j,
      ((v i ⬝ᵥ b j) / (v i ⬝ᵥ v i)) • v i := by
    change ratGramSchmidt b j = _
    rw [ratGramSchmidt]
    congr 1
    exact (Finset.sum_subtype (Finset.Iio j) (fun _ => Finset.mem_Iio)
      (fun i => ((v i ⬝ᵥ b j) / (v i ⬝ᵥ v i)) • v i)).symm
  refine ⟨v, hrec, ?_⟩
  have einner (u w : ι → ℚ) : ⟪e u, e w⟫ = (u ⬝ᵥ w : ℚ) := by
    simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Rat.cast_sum, mul_comm]
  have hgs (j : Fin n) : gramSchmidt ℝ (e ∘ b) j = e (v j) := by
    refine wellFounded_lt.induction (C := fun j => gramSchmidt ℝ (e ∘ b) j = e (v j)) j ?_
    intro j ih
    rw [gramSchmidt_def, hrec]
    apply WithLp.ofLp_injective 2
    funext a
    simp only [e, Function.comp_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Rat.cast_sub, Rat.cast_sum, Pi.smul_apply,
      smul_eq_mul, Rat.cast_mul, Rat.cast_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_Iio.mp hi), Submodule.starProjection_singleton]
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← real_inner_self_eq_norm_sq, einner,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [einner (v i) (b j)]
  have hsub (u w : ι → ℚ) : e (u - w) = e u - e w := by
    apply WithLp.ofLp_injective 2
    funext a
    exact Rat.cast_sub _ _
  have hsmul (c : ℤ) (u : ι → ℚ) : e ((c : ℚ) • u) = (c : ℝ) • e u := by
    apply WithLp.ofLp_injective 2
    funext a
    simp [e]
  have hfold (js : List (Fin n)) :
      js.foldr (fun j r => r - (round (⟪r, gramSchmidt ℝ (e ∘ b) j⟫ /
        ⟪gramSchmidt ℝ (e ∘ b) j, gramSchmidt ℝ (e ∘ b) j⟫) : ℝ) • e (b j)) (e t) =
      e (js.foldr (fun j r => r - (round ((r ⬝ᵥ v j) / (v j ⬝ᵥ v j)) : ℚ) • b j) t) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.foldr_cons]
      rw [ih]
      simp only [hgs, einner, ← Rat.cast_div, Rat.round_cast, hsub, hsmul]
  change babaiNearestPlane (e ∘ b) (e t) = e (t - _)
  simp only [babaiNearestPlane, Function.comp_apply, hfold, hsub]

end Cslib.Algorithms.NumericalLinearAlgebra.Babai
