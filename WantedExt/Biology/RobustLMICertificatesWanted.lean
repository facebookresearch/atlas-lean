/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import WantedExt.Biology.SteadyStateDataConsistencyWanted

/-! # Robust LMI certificates for inconsistent parameter boxes -/

@[expose] public section

namespace WantedExt.Biology.RobustLMICertificatesWanted

open WantedExt.Biology.SteadyStateDataConsistencyWanted

/-- A decomposition into symmetric matrices with positive semidefinite endpoint slacks. -/
def LMICertificate (d p : ℕ)
    (A0 : Matrix (Fin d) (Fin d) ℝ)
    (A : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (η : ℝ) (W : Fin p → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  A0 = ∑ j, W j ∧
    ∀ j, (W j).IsSymm ∧ (W j + η • A j).PosSemidef ∧ (W j - η • A j).PosSemidef

/-- **Robust LMI certificates and inconsistent parameter boxes.** For symmetric real
`A0, A j`, a certificate at `η > 0` ensures positive semidefiniteness throughout the
closed box `|δ j| ≤ η`. The endpoint identity is
`W j + δ j • A j = ((η + δ j) / (2 * η)) • (W j + η • A j) +
  ((η - δ j) / (2 * η)) • (W j - η • A j)`.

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
Appendix, "Proof for regions of inconsistency", Lemma 1, Equations 21–22 and the proof
identity, https://doi.org/10.1186/1471-2105-8-12. -/
theorem_wanted robustLMI_parameterBoxes :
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

end WantedExt.Biology.RobustLMICertificatesWanted
