/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Domains.Biology.Dynamics.SteadyStateDataConsistency
import Mathlib.Algebra.Order.Star.Real

/-!
# Robust LMI certificates for inconsistent parameter boxes

The certificate `LMICertificate` decomposes a matrix into symmetric matrices with
positive semidefinite endpoint slacks. For symmetric matrices, a certificate at
`η > 0` implies positive semidefiniteness throughout `|δ j| ≤ η`, by expressing
each perturbed summand as a nonnegative combination of its endpoint slacks.
For fixed matrices, the certificate residual map is affine and the certificate
set with `η ≥ 0` is convex.

For symmetric equation matrices varying affinely with the parameters and
nonnegative half-widths, nominal zero-objective dual feasibility with `γ > 0`
and a certificate at `η > 0` preserve the same multipliers throughout
`|k j - k0 j| ≤ η * Δ j`. This includes the entrywise nonnegativity of `r` and `S`
and zero diagonal of `S`, and certifies infeasibility of both problems. Division
by each half-width normalizes the displacement; the box hypothesis forces zero
displacement when the half-width is zero.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Appendix, "Proof for regions of inconsistency", Lemma 1 and Equations 21–22,
https://doi.org/10.1186/1471-2105-8-12.
-/

@[expose] public section

namespace WantedExt.Biology.RobustLMICertificatesWanted

open WantedExt.Biology.SteadyStateDataConsistencyWanted

/-- The robust LMI certificate at `η` for `A0` and directions `A j`: symmetric
matrices `W j` with `A0 = ∑ j, W j` such that `W j + η • A j` and `W j - η • A j` are
positive semidefinite for every `j`. -/
def LMICertificate (d p : ℕ)
    (A0 : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (W : Fin p → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A0 = ∑ j, W j ∧
    ∀ j, (W j).IsSymm ∧ (W j + η • A j).PosSemidef ∧ (W j - η • A j).PosSemidef

private theorem robust_psd (d p : ℕ)
    (A0 : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (hη : 0 < η) (W : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hc : LMICertificate d p A0 A η W)
    (δ : Fin p → ℝ) (hb : ∀ j, |δ j| ≤ η) :
    (A0 + ∑ j, δ j • A j).PosSemidef := by
  have hj (j : Fin p) : (W j + δ j • A j).PosSemidef := by
    have hbounds := abs_le.mp (hb j)
    have hp : 0 ≤ (η + δ j) / (2 * η) :=
      div_nonneg (by linarith) (by positivity)
    have hm : 0 ≤ (η - δ j) / (2 * η) :=
      div_nonneg (by linarith) (by positivity)
    have hid : W j + δ j • A j =
        ((η + δ j) / (2 * η)) • (W j + η • A j) +
        ((η - δ j) / (2 * η)) • (W j - η • A j) := by
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hid]
    exact ((hc.2 j).2.1.smul hp).add ((hc.2 j).2.2.smul hm)
  rw [hc.1, ← Finset.sum_add_distrib]
  exact Matrix.posSemidef_sum _ (fun j _ => hj j)

private theorem affine_certificate (d p : ℕ)
    (A0 : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    ∃ F : (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) →ᵃ[ℝ]
        (ℝ × Matrix (Fin d) (Fin d) ℝ ×
          (Fin p → Matrix (Fin d) (Fin d) ℝ) ×
          (Fin p → Matrix (Fin d) (Fin d) ℝ)),
      ∀ z, F z = (z.1, A0 - ∑ j, z.2 j,
        (fun j => z.2 j + z.1 • A j), (fun j => z.2 j - z.1 • A j)) := by
  let E := Fin p → Matrix (Fin d) (Fin d) ℝ
  let t : (ℝ × E) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ E
  let w (j : Fin p) : (ℝ × E) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (LinearMap.proj j).comp (LinearMap.snd ℝ ℝ E)
  let v (j : Fin p) := t.smulRight (A j)
  refine ⟨t.toAffineMap.prod
    ((AffineMap.const ℝ (ℝ × E) A0 - (∑ j, w j).toAffineMap).prod
      ((LinearMap.pi (fun j => w j + v j)).toAffineMap.prod
        (LinearMap.pi (fun j => w j - v j)).toAffineMap)), ?_⟩
  intro z
  simp [t, w, v, LinearMap.sum_apply]
  exact ⟨rfl, rfl, rfl⟩

private theorem convex_certificate (d p : ℕ)
    (A0 : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ {z : ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ) |
      0 ≤ z.1 ∧ LMICertificate d p A0 A z.1 z.2} := by
  rintro x ⟨hx, hxc⟩ y ⟨hy, hyc⟩ a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy), ?_, ?_⟩
  · change A0 = ∑ j, (a • x.2 j + b • y.2 j)
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      ← hxc.1, ← hyc.1, ← add_smul, hab, one_smul]
  · intro j
    change (a • x.2 j + b • y.2 j).IsSymm ∧
      (a • x.2 j + b • y.2 j + (a * x.1 + b * y.1) • A j).PosSemidef ∧
      (a • x.2 j + b • y.2 j - (a * x.1 + b * y.1) • A j).PosSemidef
    refine ⟨((hxc.2 j).1.smul a).add ((hyc.2 j).1.smul b), ?_, ?_⟩
    · have hid : a • x.2 j + b • y.2 j + (a * x.1 + b * y.1) • A j =
          a • (x.2 j + x.1 • A j) + b • (y.2 j + y.1 • A j) := by
        ext u v
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hid]
      exact ((hxc.2 j).2.1.smul ha).add ((hyc.2 j).2.1.smul hb)
    · have hid : a • x.2 j + b • y.2 j - (a * x.1 + b * y.1) • A j =
          a • (x.2 j - x.1 • A j) + b • (y.2 j - y.1 • A j) := by
        ext u v
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hid]
      exact ((hxc.2 j).2.2.smul ha).add ((hyc.2 j).2.2.smul hb)

/-- **Robust LMI certificates and inconsistent parameter boxes.** For symmetric real
`A0, A j`, a certificate at `η > 0` ensures positive semidefiniteness throughout the
closed box `|δ j| ≤ η`.

For fixed matrices, the objective `η`, decomposition residual and endpoint slacks form
an affine map, and the nonnegative-width certificate set is convex. Thus maximizing
`η` subject to the displayed equality and semidefinite constraints is one semidefinite
program; no boundedness or attainment of its optimum is asserted.

For steady-state data consistency, only the symmetric equation matrices depend on the
parameters, via `Q k i = Q0 i + ∑ j, (k j - k0 j) • Qdir i j`.
With positive half-widths this is the source's normalized formula
`δ j = (k j - k0 j) / Δ j`, `Q k i = Q0 i + ∑ j, (δ j * Δ j) • Qdir i j`.
Nonnegative half-widths also allow zero-width coordinates: the closed box fixes those
parameters at their nominal values without division. The parameter count `p`, species
count `n` and measurement count `m` are independent.

Fix nominal dual-feasible multipliers with `γ > 0`. The nominal slack `A0` and directions
`A j = (-Δ j) • ∑ i, lam i • Qdir i j` use the zero-objective dual sign convention.
A robust certificate preserves the same multipliers on the entire parameter box and
certifies infeasibility of both the relaxation and the original data consistency problem.
The conditions on `r` and `S` are those of `DualFeasible`, including entrywise
nonnegativity of `S`. These infeasibility conclusions are stated directly.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Appendix, "Proof for regions of inconsistency", Lemma 1 and Equations 21–22,
https://doi.org/10.1186/1471-2105-8-12. -/
public theorem robustLMI_parameterBoxes :
    (∀ (d p : ℕ) (A0 : Matrix (Fin d) (Fin d) ℝ)
      (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
      (hA0 : A0.IsSymm) (hA : ∀ j, (A j).IsSymm)
      (η : ℝ) (hη : 0 < η) (W : Fin p → Matrix (Fin d) (Fin d) ℝ)
      (hcert : LMICertificate d p A0 A η W)
      (δ : Fin p → ℝ) (hbox : ∀ j, |δ j| ≤ η),
      (A0 + ∑ j, δ j • A j).PosSemidef) ∧
    (∀ (d p : ℕ) (A0 : Matrix (Fin d) (Fin d) ℝ)
      (A : Fin p → Matrix (Fin d) (Fin d) ℝ),
      (∃ F : (ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ)) →ᵃ[ℝ]
          (ℝ × Matrix (Fin d) (Fin d) ℝ ×
            (Fin p → Matrix (Fin d) (Fin d) ℝ) ×
            (Fin p → Matrix (Fin d) (Fin d) ℝ)),
        ∀ z, F z = (z.1, A0 - ∑ j, z.2 j,
          (fun j => z.2 j + z.1 • A j), (fun j => z.2 j - z.1 • A j))) ∧
      Convex ℝ {z : ℝ × (Fin p → Matrix (Fin d) (Fin d) ℝ) |
        0 ≤ z.1 ∧ LMICertificate d p A0 A z.1 z.2}) ∧
    (∀ (n m p : ℕ)
      (Q0 : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (Qdir : Fin n → Fin p → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (hQ0 : ∀ i, (Q0 i).IsSymm) (hQdir : ∀ i j, (Qdir i j).IsSymm)
      (k0 Δ : Fin p → ℝ) (hΔ : ∀ j, 0 ≤ Δ j)
      (M : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ε : ℝ),
      let L := measMatrix m n M b ε
      let Q := fun (k : Fin p → ℝ) (i : Fin n) =>
        Q0 i + ∑ j, (k j - k0 j) • Qdir i j
      ∀ (γ : ℝ) (lam : Fin n → ℝ) (r : Fin m × Bool → ℝ)
        (S : Matrix (Fin m × Bool) (Fin m × Bool) ℝ)
        (hdual : DualFeasible m n 0 Q0 L γ lam r S) (hγ : 0 < γ),
        let A0 := -(γ • Matrix.vecMulVec (e1 n) (e1 n) +
          (∑ i, lam i • Q0 i) +
          Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r) +
          Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n) +
          Matrix.transpose L * S * L)
        let A := fun j : Fin p => (-Δ j) • (∑ i, lam i • Qdir i j)
        ∀ (η : ℝ) (hη : 0 < η)
          (W : Fin p → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          (hcert : LMICertificate (n + 1) p A0 A η W)
          (k : Fin p → ℝ) (hbox : ∀ j, |k j - k0 j| ≤ η * Δ j),
          DualFeasible m n 0 (Q k) L γ lam r S ∧
            ¬ (∃ X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
              RelaxFeasible m n (Q k) L X) ∧
            ¬ (∃ y : Fin n → ℝ,
              IsSteady n (Q k) y ∧ DataBounds m n M b ε y))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro d p A0 A _ _ η hη W hc δ hb
    exact robust_psd d p A0 A η hη W hc δ hb
  · intro d p A0 A
    exact ⟨affine_certificate d p A0 A, convex_certificate d p A0 A⟩
  · intro n m p Q0 Qdir hQ0 hQdir k0 Δ hΔ M b ε L Q γ lam r S hd hγ A0 A η hη W hc k hb
    let δ := fun j => (k j - k0 j) / Δ j
    have hδ (j : Fin p) : |δ j| ≤ η := by
      by_cases hz : Δ j = 0
      · simpa [δ, hz] using hη.le
      · have hp : 0 < Δ j := lt_of_le_of_ne (hΔ j) (Ne.symm hz)
        simpa only [δ, abs_div, abs_of_pos hp, div_le_iff₀ hp] using hb j
    have hstep (j : Fin p) : δ j * Δ j = k j - k0 j := by
      by_cases hz : Δ j = 0
      · have he : k j - k0 j = 0 := by
          have hh := abs_le.mp (hb j)
          rw [hz, mul_zero] at hh
          linarith
        simp [δ, hz, he]
      · exact div_mul_cancel₀ _ hz
    have hsig : (∑ i, lam i • Q k i) =
        (∑ i, lam i • Q0 i) +
          ∑ j, (k j - k0 j) • (∑ i, lam i • Qdir i j) := by
      simp only [Q, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact smul_comm _ _ _
    have hdir (j : Fin p) : δ j • A j =
        -((k j - k0 j) • (∑ i, lam i • Qdir i j)) := by
      dsimp [A]
      rw [smul_smul, mul_neg, hstep, neg_smul]
    have hslack : A0 + ∑ j, δ j • A j =
        (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) -
          (γ • Matrix.vecMulVec (e1 n) (e1 n) + (∑ i, lam i • Q k i) +
            Matrix.vecMulVec (e1 n) ((Matrix.transpose L).mulVec r) +
            Matrix.vecMulVec ((Matrix.transpose L).mulVec r) (e1 n) +
            Matrix.transpose L * S * L) := by
      rw [hsig]
      simp only [hdir, Finset.sum_neg_distrib, zero_sub, A0]
      abel
    have hd' : DualFeasible m n 0 (Q k) L γ lam r S := by
      refine ⟨?_, hd.2⟩
      rw [← hslack]
      exact robust_psd (n + 1) p A0 A η hη W hc δ hδ
    have hQ (i : Fin n) : (Q k i).IsSymm := by
      apply (hQ0 i).add
      change (∑ j, (k j - k0 j) • Qdir i j).transpose = _
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, (hQdir i _).eq]
    exact ⟨hd', (semidefiniteRelaxation_dataConsistency n m (Q k) hQ M b ε).2.2
      γ lam r S hd' hγ⟩

end WantedExt.Biology.RobustLMICertificatesWanted
