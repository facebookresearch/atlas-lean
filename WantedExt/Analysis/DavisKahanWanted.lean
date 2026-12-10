/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt
public import MathlibExt.Analysis.InnerProductSpace.WeylPerturbation
public import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
public import MathlibExt.LinearAlgebra.Matrix.RealSVD
import Mathlib.Tactic

namespace WantedExt.Analysis.DavisKahanWanted

open Matrix
open scoped Matrix.Norms.Frobenius

/--
**Davis–Kahan sin θ theorem with a population eigengap.** Let `S` and `Shat` be real
symmetric `p × p` matrices with eigenvalues `ev 0 ≥ ⋯ ≥ ev (p - 1)` and
`evhat 0 ≥ ⋯ ≥ evhat (p - 1)` in decreasing order. Fix `1 ≤ r ≤ s ≤ p` and put
`d = s - r + 1`. Let `δ > 0` lie below the one-sided eigengaps of `S`, that is,
below `ev (r - 2) - ev (r - 1)` when `1 < r` and below `ev (s - 1) - ev s` when
`s < p` (the missing side contributes `+∞` when `r = 1` or `s = p`). In particular,
take `δ = min (ev (r - 2) - ev (r - 1)) (ev (s - 1) - ev s)` when `1 < r` and `s < p`,
`δ = ev (s - 1) - ev s` when `r = 1` and `s < p` (left hypothesis vacuous), and
`δ = ev (r - 2) - ev (r - 1)` when `1 < r` and `s = p` (right hypothesis vacuous);
when `r = 1` and `s = p` both hypotheses are vacuous, the page's gap is `+∞`, and the
explicit zero bounds below give the page's right-hand-side-zero conclusions. Let `V`
and `Vhat` be real `p × d` matrices with orthonormal columns such that the `j`-th
column of `V` (resp. `Vhat`) is an eigenvector of `S` (resp. `Shat`) for the eigenvalue
`ev (r - 1 + j)` (resp. `evhat (r - 1 + j)`). Write `σ₀ ≥ ⋯ ≥ σ_{d-1}` for the singular
values of `Vhatᵀ * V`, `θᵢ = arccos σᵢ` for the principal angles, and `sinΘ(Vhat, V)`
for the diagonal matrix with entries `sin θᵢ`. Then, with `‖·‖` the Frobenius norm on
matrices and the operator norm on continuous linear maps,

`‖sinΘ(Vhat, V)‖ ≤ 2 * min (√d * ‖Shat - S‖) ‖Shat - S‖ / δ`, and

there is an orthogonal `d × d` matrix `O` with
`‖Vhat * O - V‖ ≤ 2 ^ (3/2) * min (√d * ‖Shat - S‖) ‖Shat - S‖ / δ`.

When `r = 1` and `s = p` (so `d = p`), `‖sinΘ(Vhat, V)‖ = 0` and there is orthogonal
`O` with `‖Vhat * O - V‖ = 0`, the page's infinite-gap zero bounds (equal to `≤ 0`
since norms are nonnegative). For a single eigenvector, `r = s = j` and `d = 1`, the
column index is `r - 1 + 0 = j - 1`, `sinΘ` is the `1 × 1` diagonal with entry
`sin (arccos σ₀)` whose Frobenius norm is `|sin …| = sin …` (as
`sin (arccos σ) = √(1 - σ ^ 2) ≥ 0`), and `min (√1 * ‖Shat - S‖) ‖Shat - S‖ = ‖Shat - S‖`
since `√1 = 1` and the operator norm is at most the Frobenius norm; hence the first
bound is Corollary 3,
`sin θ ≤ 2 * ‖Shat - S‖ / min (ev (j - 2) - ev (j - 1)) (ev (j - 1) - ev j)`.
Both constants `2` and `2 ^ (3/2)` are sharp: every `C < 2` (resp. `C < 2 ^ (3/2)`)
admits admissible data as above violating the corresponding bound with `C` in place of
the constant, with the alignment bound failing for every orthogonal `O`.

Only the eigenvalues of `S` enter the gap condition. The singular values of
`Vhatᵀ * V` lie in `[0, 1]` by the orthonormality hypotheses. Over `ℝ`,
`Matrix.IsHermitian` is symmetry of the matrix.

Source: Y. Yu, T. Wang and R. J. Samworth, A useful variant of the Davis–Kahan
theorem for statisticians, _Biometrika_ 102 (2015), 315–323,
DOI 10.1093/biomet/asv008; preprint arXiv:1405.0680v1 (2014), Theorem 2, Corollary 3,
and the sharpness example in Section 2.
-/
theorem_wanted davis_kahan_sin_theta_population_gap
    {p : ℕ} (S Shat : Matrix (Fin p) (Fin p) ℝ)
    (hS : S.IsHermitian) (hShat : Shat.IsHermitian)
    (ev evhat : Fin p → ℝ)
    (hev : ev = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS).eigenvalues
      finrank_euclideanSpace_fin)
    (hevhat : evhat = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat).eigenvalues
      finrank_euclideanSpace_fin)
    (r s d : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) (hsp : s ≤ p) (hd : d = s - r + 1)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap_left : ∀ _ : 1 < r, δ ≤
      ev ⟨r - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_two) (Nat.le_trans hrs hsp)⟩ -
      ev ⟨r - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
        Nat.zero_lt_one hr) Nat.zero_lt_one) (Nat.le_trans hrs hsp)⟩)
    (hgap_right : ∀ (hlt : s < p), δ ≤
      ev ⟨s - 1, Nat.lt_of_le_of_lt (Nat.sub_le s 1) hlt⟩ - ev ⟨s, hlt⟩)
    (V Vhat : Matrix (Fin p) (Fin d) ℝ)
    (hV : Vᵀ * V = 1) (hVhat : Vhatᵀ * Vhat = 1)
    (heigV : ∀ j : Fin d, S *ᵥ (fun i => V i j) =
      ev ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => V i j))
    (heigVhat : ∀ j : Fin d, Shat *ᵥ (fun i => Vhat i j) =
      evhat ⟨r - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd) (r - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r - 1) (s - r) 1).symm.trans
          ((Nat.add_right_comm (r - 1) (s - r) 1).trans
            ((congrArg (· + (s - r)) (Nat.sub_add_cancel hr)).trans
              (Nat.add_sub_cancel' hrs))))) hsp)⟩ • (fun i => Vhat i j)) :
    (‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
      ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ ≤
      2 * min (√(d : ℝ) * ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖)
        ‖Shat - S‖ / δ) ∧
    (∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
      ‖Vhat * O - V‖ ≤
        (2 : ℝ) ^ (3 / 2 : ℝ) * min (√(d : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat - S)).toContinuousLinearMap‖) ‖Shat - S‖ / δ) ∧
    ((r = 1 ∧ s = p) →
      ‖Matrix.diagonal (fun j : Fin d => Real.sin (Real.arccos
        ((Matrix.toEuclideanLin (Vhatᵀ * V)).singularValues j.val)))‖ = 0 ∧
      ∃ O : Matrix (Fin d) (Fin d) ℝ, O ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        ‖Vhat * O - V‖ = 0) ∧
    (∀ C : ℝ, C < 2 →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        C * min (√(d' : ℝ) *
          ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
          ‖Matrix.diagonal (fun j : Fin d' => Real.sin (Real.arccos
            ((Matrix.toEuclideanLin (Vhat'ᵀ * V')).singularValues j.val)))‖) ∧
    ∀ C : ℝ, C < (2 : ℝ) ^ (3 / 2 : ℝ) →
      ∃ (p' : ℕ) (S' Shat' : Matrix (Fin p') (Fin p') ℝ)
        (hS' : S'.IsHermitian) (hShat' : Shat'.IsHermitian)
        (ev' evhat' : Fin p' → ℝ)
        (hev' : ev' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS').eigenvalues
          finrank_euclideanSpace_fin)
        (hevhat' : evhat' = (Matrix.isSymmetric_toEuclideanLin_iff.mpr hShat').eigenvalues
          finrank_euclideanSpace_fin)
        (r' s' d' : ℕ) (hr' : 1 ≤ r') (hrs' : r' ≤ s') (hsp' : s' ≤ p')
        (hd' : d' = s' - r' + 1)
        (δ' : ℝ) (hδ' : 0 < δ')
        (hgap_left' : ∀ _ : 1 < r', δ' ≤
          ev' ⟨r' - 2, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_two) (Nat.le_trans hrs' hsp')⟩ -
          ev' ⟨r' - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le
            Nat.zero_lt_one hr') Nat.zero_lt_one) (Nat.le_trans hrs' hsp')⟩)
        (hgap_right' : ∀ (hlt : s' < p'), δ' ≤
          ev' ⟨s' - 1, Nat.lt_of_le_of_lt (Nat.sub_le s' 1) hlt⟩ - ev' ⟨s', hlt⟩)
        (V' Vhat' : Matrix (Fin p') (Fin d') ℝ)
        (hV' : V'ᵀ * V' = 1) (hVhat' : Vhat'ᵀ * Vhat' = 1)
        (heigV' : ∀ j : Fin d', S' *ᵥ (fun i => V' i j) =
          ev' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => V' i j))
        (heigVhat' : ∀ j : Fin d', Shat' *ᵥ (fun i => Vhat' i j) =
          evhat' ⟨r' - 1 + j.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_eq j.isLt hd') (r' - 1))
        (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (r' - 1) (s' - r') 1).symm.trans
          ((Nat.add_right_comm (r' - 1) (s' - r') 1).trans
            ((congrArg (· + (s' - r')) (Nat.sub_add_cancel hr')).trans
              (Nat.add_sub_cancel' hrs'))))) hsp')⟩ • (fun i => Vhat' i j)),
        ∀ O : Matrix (Fin d') (Fin d') ℝ, O ∈ Matrix.orthogonalGroup (Fin d') ℝ →
          C * min (√(d' : ℝ) *
            ‖(Matrix.toEuclideanLin (Shat' - S')).toContinuousLinearMap‖) ‖Shat' - S'‖ / δ' <
            ‖Vhat' * O - V'‖

end WantedExt.Analysis.DavisKahanWanted
