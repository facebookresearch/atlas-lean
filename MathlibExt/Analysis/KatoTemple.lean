/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.CourantFischer
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Matrix.RayleighResidualGap


/-!
# Kato–Temple inequality

For a finite Hermitian complex matrix and a unit vector, an open real interval
containing its Rayleigh quotient and exactly one eigenvalue value gives two bounds
on the Rayleigh-quotient error in terms of the squared residual norm. The proof
applies the residual bound to the eigenvalue-free subinterval on either side of
that eigenvalue, with equality of the quotient and eigenvalue handled separately.

## Main results

* `WantedExt.Analysis.KatoTempleWanted.kato_temple`: the two error bounds.

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
  SIAM, 2011, Section 3.2.2, Theorem 3.8 (Kato and Temple) and its proof.
  <https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/

public section

namespace WantedExt.Analysis.KatoTempleWanted

open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)

/--
**Kato–Temple inequality.** Let `A` be a Hermitian `n × n` complex matrix over a
finite index type, let `u` be a unit vector, let `ρ = rayleighForm A.toEuclideanLin u`
be its Rayleigh quotient, and let `r = A.toEuclideanLin u - ρ • u` be its residual.
Suppose the open real interval `(α, β)` contains `ρ` and exactly one eigenvalue `lam`
of `A`. Then the Rayleigh-quotient error satisfies

`-(‖r‖ ^ 2 / (ρ - α)) ≤ ρ - lam ∧ ρ - lam ≤ ‖r‖ ^ 2 / (β - ρ)`.

Eigenvalues are stated via `Module.End.HasEigenvalue` of `A.toEuclideanLin`, as in
`Matrix.IsHermitian.rayleigh_residual_gap`.

Source: Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, revised edition,
SIAM, 2011, Section 3.2.2, Theorem 3.8 (Kato and Temple) and its proof.
<https://www-users.cse.umn.edu/~saad/eig_book_2ndEd.pdf>
-/
public theorem kato_temple {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (u : EuclideanSpace ℂ n) (hu : ‖u‖ = 1)
    (α β lam : ℝ) :
    let T : Module.End ℂ (EuclideanSpace ℂ n) := A.toEuclideanLin
    let ρ := rayleighForm T u
    let r := T u - (ρ : ℂ) • u
    ρ ∈ Set.Ioo α β → lam ∈ Set.Ioo α β → T.HasEigenvalue (lam : ℂ) →
      (∀ μ ∈ Set.Ioo α β, T.HasEigenvalue (μ : ℂ) → μ = lam) →
      -(‖r‖ ^ 2 / (ρ - α)) ≤ ρ - lam ∧ ρ - lam ≤ ‖r‖ ^ 2 / (β - ρ)
    := by
  intro T ρ r hρ hlam _ huniq
  have hleft : 0 < ρ - α := sub_pos.mpr hρ.1
  have hright : 0 < β - ρ := sub_pos.mpr hρ.2
  have hnonneg : 0 ≤ ‖r‖ ^ 2 := sq_nonneg _
  have hquotLeft := div_nonneg hnonneg hleft.le
  have hquotRight := div_nonneg hnonneg hright.le
  rcases lt_trichotomy ρ lam with hlt | heq | hgt
  · have hgap : ∀ μ ∈ Set.Ioo α lam, ¬ T.HasEigenvalue (μ : ℂ) := by
      intro μ hμ he
      have h := huniq μ ⟨hμ.1, hμ.2.trans hlam.2⟩ he
      exact (ne_of_lt hμ.2) h
    have hbound := hA.rayleigh_residual_gap u hu α lam ⟨hρ.1, hlt⟩ hgap
    have hdiv : lam - ρ ≤ ‖r‖ ^ 2 / (ρ - α) := (le_div_iff₀ hleft).2 hbound
    constructor <;> linarith
  · constructor <;> linarith
  · have hgap : ∀ μ ∈ Set.Ioo lam β, ¬ T.HasEigenvalue (μ : ℂ) := by
      intro μ hμ he
      have h := huniq μ ⟨hlam.1.trans hμ.1, hμ.2⟩ he
      exact (ne_of_gt hμ.1) h
    have hbound := hA.rayleigh_residual_gap u hu lam β ⟨hgt, hρ.2⟩ hgap
    have hdiv : ρ - lam ≤ ‖r‖ ^ 2 / (β - ρ) :=
      (le_div_iff₀ hright).2 (by simpa only [mul_comm] using hbound)
    constructor <;> linarith

end WantedExt.Analysis.KatoTempleWanted
