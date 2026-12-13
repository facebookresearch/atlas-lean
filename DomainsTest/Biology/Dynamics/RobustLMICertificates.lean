/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.RobustLMICertificates
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for robust LMI certificates

Diagonal matrices test both signed endpoints and the interior of a robust box,
an affine certificate map, a nontrivial convex combination of zero and positive
certificate widths, and inconsistency
on a parameter box with one positive and one zero half-width. Points outside
the matrix and parameter boxes demonstrate why their restrictions matter.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Appendix, "Proof for regions of inconsistency", Lemma 1 and Equations 21–22,
https://doi.org/10.1186/1471-2105-8-12.
-/

namespace DomainsTest.Biology.RobustLMICertificates

open WantedExt.Biology.RobustLMICertificatesWanted
open WantedExt.Biology.SteadyStateDataConsistencyWanted

private noncomputable def D (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a, b]

private theorem diagonal_certificate (η : ℝ) (hη : 0 ≤ η) (hη2 : η ≤ 2) :
    LMICertificate 2 1 (D 2 2) (fun _ => D 1 (-1)) η (fun _ => D 2 2) := by
  refine ⟨by simp, fun _ => ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩⟩
  · have he : D 2 2 + η • D 1 (-1) = D (2 + η) (2 - η) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal, sub_eq_add_neg]
    rw [he]
    simp only [D, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp <;> linarith
  · have he : D 2 2 - η • D 1 (-1) = D (2 - η) (2 + η) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal, sub_eq_add_neg]
    rw [he]
    simp only [D, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp <;> linarith

example : (D 2 2 + (-1 : ℝ) • D 1 (-1)).PosSemidef ∧
    (D 2 2 + (1 : ℝ) • D 1 (-1)).PosSemidef ∧
    (D 2 2 + (1 / 2 : ℝ) • D 1 (-1)).PosSemidef ∧
    ¬ (D 2 2 + (3 : ℝ) • D 1 (-1)).PosSemidef := by
  have h (δ : ℝ) (hδ : |δ| ≤ 1) : (D 2 2 + δ • D 1 (-1)).PosSemidef := by
    simpa using robustLMI_parameterBoxes.1 2 1 (D 2 2) (fun _ => D 1 (-1))
      (Matrix.isSymm_diagonal _) (fun _ => Matrix.isSymm_diagonal _)
      1 (by norm_num) (fun _ => D 2 2) (diagonal_certificate 1 (by norm_num) (by norm_num))
      (fun _ => δ) (fun _ => hδ)
  refine ⟨h (-1) (by norm_num), h 1 (by norm_num), h (1 / 2) (by norm_num), ?_⟩
  intro hp
  have hh := hp.diag_nonneg (i := (1 : Fin 2))
  norm_num [D, Matrix.diagonal] at hh

example : 0 ≤ (3 / 4 : ℝ) ∧
    LMICertificate 2 1 (D 2 2) (fun _ => D 1 (-1)) (3 / 4) (fun _ => D 2 2) := by
  have hc := (robustLMI_parameterBoxes.2.1 2 1 (D 2 2) (fun _ => D 1 (-1))).2
  have hx : ((0 : ℝ), fun _ : Fin 1 => D 2 2) ∈
      {z : ℝ × (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) |
        0 ≤ z.1 ∧ LMICertificate 2 1 (D 2 2) (fun _ => D 1 (-1)) z.1 z.2} :=
    ⟨by norm_num, diagonal_certificate 0 (by norm_num) (by norm_num)⟩
  have hy : ((3 / 2 : ℝ), fun _ : Fin 1 => D 2 2) ∈
      {z : ℝ × (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) |
        0 ≤ z.1 ∧ LMICertificate 2 1 (D 2 2) (fun _ => D 1 (-1)) z.1 z.2} :=
    ⟨by norm_num, diagonal_certificate (3 / 2) (by norm_num) (by norm_num)⟩
  have hh := hc hx hy (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
  have he : (1 / 2 : ℝ) • ((0 : ℝ), fun _ : Fin 1 => D 2 2) +
      (1 / 2 : ℝ) • ((3 / 2 : ℝ), fun _ : Fin 1 => D 2 2) =
      ((3 / 4 : ℝ), fun _ : Fin 1 => D 2 2) := by
    ext i j k <;> norm_num [D, Matrix.diagonal, Prod.smul_mk]
    split_ifs <;> ring
  simpa only [he, Set.mem_ofPred_eq, Prod.fst, Prod.snd] using hh

example : ∃ F : (ℝ × (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)) →ᵃ[ℝ]
      (ℝ × Matrix (Fin 2) (Fin 2) ℝ ×
        (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) ×
        (Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)),
    F (1, fun _ => D 2 2) =
      (1, 0, (fun _ => D 3 1), (fun _ => D 1 3)) := by
  obtain ⟨F, hF⟩ := (robustLMI_parameterBoxes.2.1 2 1 (D 2 2)
    (fun _ => D 1 (-1))).1
  refine ⟨F, ?_⟩
  rw [hF]
  ext i j k <;> norm_num [D, Matrix.diagonal]
  all_goals fin_cases j <;> fin_cases k <;> norm_num

private noncomputable def Q0 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => D (-2) 0

private noncomputable def Qdir : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => ![D 1 0, D 0 1]

private noncomputable def Q (k : Fin 2 → ℝ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => Q0 i + ∑ j, k j • Qdir i j

private noncomputable def M : Matrix (Fin 1) (Fin 1) ℝ := !![1]

private noncomputable def L := measMatrix 1 1 M (fun _ => 1) 0

private theorem outer_e1 : Matrix.vecMulVec (e1 1) (e1 1) = D 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e1, D, Matrix.vecMulVec, Matrix.diagonal]

private theorem box_inconsistent (k : Fin 2 → ℝ) (hk : |k 0| ≤ 1) (hk1 : k 1 = 0) :
    DualFeasible 1 1 0 (Q k) L 1 (fun _ => 1) 0 0 ∧
      ¬ (∃ X : Matrix (Fin 2) (Fin 2) ℝ, RelaxFeasible 1 1 (Q k) L X) ∧
      ¬ (∃ y : Fin 1 → ℝ, IsSteady 1 (Q k) y ∧ DataBounds 1 1 M (fun _ => 1) 0 y) := by
  have hd : DualFeasible 1 1 0 Q0 L 1 (fun _ => 1) 0 0 := by
    refine ⟨?_, by simp, by simp, by simp⟩
    have he : (0 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1) + (∑ i : Fin 1, (1 : ℝ) • Q0 i) +
          Matrix.vecMulVec (e1 1) ((Matrix.transpose L).mulVec 0) +
          Matrix.vecMulVec ((Matrix.transpose L).mulVec 0) (e1 1) +
          Matrix.transpose L * (0 : Matrix (Fin 1 × Bool) (Fin 1 × Bool) ℝ) * L) = D 1 0 := by
      rw [outer_e1]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Q0, D, Matrix.diagonal]
    change (0 - ((1 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1) +
      (∑ i : Fin 1, (1 : ℝ) • Q0 i) +
      Matrix.vecMulVec (e1 1) ((Matrix.transpose L).mulVec 0) +
      Matrix.vecMulVec ((Matrix.transpose L).mulVec 0) (e1 1) +
      Matrix.transpose L * (0 : Matrix (Fin 1 × Bool) (Fin 1 × Bool) ℝ) * L)).PosSemidef
    rw [he]
    simp only [D, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  let W : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![D 1 0, 0]
  have hc : LMICertificate 2 2 (D 1 0) (fun j => (-(![1, 0] : Fin 2 → ℝ) j) •
      ∑ i : Fin 1, (1 : ℝ) • Qdir i j) 1 W := by
    refine ⟨by simp [W, Fin.sum_univ_two], ?_⟩
    intro j
    fin_cases j
    · refine ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
      · convert Matrix.PosSemidef.zero (n := Fin 2) (R := ℝ) using 1
        ext i j
        simp [W, Qdir, D, Matrix.diagonal]
      · have he : W 0 - (1 : ℝ) • ((-(![1, 0] : Fin 2 → ℝ) 0) •
            ∑ i : Fin 1, (1 : ℝ) • Qdir i 0) = D 2 0 := by
          ext i j
          fin_cases i <;> fin_cases j <;> norm_num [W, Qdir, D, Matrix.diagonal]
        change (W 0 - (1 : ℝ) • ((-(![1, 0] : Fin 2 → ℝ) 0) •
          ∑ i : Fin 1, (1 : ℝ) • Qdir i 0)).PosSemidef
        rw [he]
        simp only [D, Matrix.posSemidef_diagonal_iff]
        intro i
        fin_cases i <;> norm_num
    · norm_num [W, Qdir, Matrix.isSymm_zero, Matrix.PosSemidef.zero]
  have hh := robustLMI_parameterBoxes.2.2 1 1 2 Q0 Qdir
    (fun _ => Matrix.isSymm_diagonal _) (by intro i j; fin_cases j <;> exact Matrix.isSymm_diagonal _)
    0 ![1, 0] (by intro j; fin_cases j <;> norm_num) M (fun _ => 1) 0
    1 (fun _ => 1) 0 0 hd (by norm_num) 1 (by norm_num) W
  have ha0 : -((1 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1) + (∑ i : Fin 1, (1 : ℝ) • Q0 i) +
      Matrix.vecMulVec (e1 1) ((Matrix.transpose L).mulVec 0) +
      Matrix.vecMulVec ((Matrix.transpose L).mulVec 0) (e1 1) +
      Matrix.transpose L * (0 : Matrix (Fin 1 × Bool) (Fin 1 × Bool) ℝ) * L) = D 1 0 := by
    rw [outer_e1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q0, D, Matrix.diagonal]
  have hc' := hc
  rw [← ha0] at hc'
  have hbox : ∀ j : Fin 2, |k j - (0 : Fin 2 → ℝ) j| ≤ (1 : ℝ) * ![1, 0] j := by
    intro j
    fin_cases j
    · simpa using hk
    · simp [hk1]
  change DualFeasible 1 1 0 (fun i => Q0 i + ∑ j, k j • Qdir i j) L
    1 (fun _ => 1) 0 0 ∧
    (¬ ∃ X, RelaxFeasible 1 1 (fun i => Q0 i + ∑ j, k j • Qdir i j) L X) ∧
    ¬ ∃ y, IsSteady 1 (fun i => Q0 i + ∑ j, k j • Qdir i j) y ∧
      DataBounds 1 1 M (fun _ => 1) 0 y
  simpa only [L, Pi.zero_apply, sub_zero] using hh hc' k hbox

example : (¬ ∃ y, IsSteady 1 (Q ![-1, 0]) y ∧ DataBounds 1 1 M (fun _ => 1) 0 y) ∧
    (¬ ∃ X, RelaxFeasible 1 1 (Q ![1, 0]) L X) ∧
    (¬ ∃ X, RelaxFeasible 1 1 (Q ![1 / 2, 0]) L X) := by
  exact ⟨(box_inconsistent ![-1, 0] (by norm_num) rfl).2.2,
    (box_inconsistent ![1, 0] (by norm_num) rfl).2.1,
    (box_inconsistent ![1 / 2, 0] (by norm_num) rfl).2.1⟩

example : IsSteady 1 (Q ![1, 1]) (fun _ => 1) ∧
    DataBounds 1 1 M (fun _ => 1) 0 (fun _ => 1) := by
  have he : Q ![1, 1] 0 = D (-1) 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, Q0, Qdir, D, Matrix.diagonal, Fin.sum_univ_two]
  constructor
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, he]
    norm_num [D, xOf, Matrix.diagonal, dotProduct, Matrix.mulVec]
    rw [Fin.sum_univ_two]
    norm_num
  · intro j
    fin_cases j
    norm_num [M, Matrix.mulVec, dotProduct]

end DomainsTest.Biology.RobustLMICertificates
