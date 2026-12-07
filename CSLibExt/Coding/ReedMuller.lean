/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Reed–Muller evaluation codes

The Reed–Muller code is the linear image of Mathlib's submodule of multivariate polynomials of
bounded total degree under evaluation at every point.

## References

* Venkatesan Guruswami, Atri Rudra, and Madhu Sudan, *Essential Coding Theory*,
  draft of August 26, 2025, Definition 9.1.3 (Reed–Muller codes).
  https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf
-/

public section

namespace Cslib.CodingTheory.ReedMuller

open MvPolynomial

/-- **Reed–Muller code.** For a field $F$, a variable index type $\sigma$, and a natural
number $d$, this is the linear code of evaluation tables on $\sigma \to F$ of polynomials
in $F[X_i : i \in \sigma]$ of total degree at most $d$. Neither $F$ nor $\sigma$ is required
to be finite. For finite $F$ and $\sigma$ this is the evaluation-table model of
Guruswami, Rudra, and Sudan, *Essential Coding Theory*, Definition 9.1.3. -/
noncomputable def code (F σ : Type*) [Field F] (d : ℕ) : LinearCode F (σ → F) :=
  (restrictTotalDegree σ F d).map (LinearMap.pi fun x ↦ (aeval x).toLinearMap)

/-- **Membership in a Reed–Muller code.** Over a field $F$ and any variable index type, a word
belongs to the code of order $d$ if and only if some polynomial of total degree at most $d$
agrees with it at every evaluation point. -/
theorem mem_code_iff {F σ : Type*} [Field F] {d : ℕ} {w : (σ → F) → F} :
    w ∈ code F σ d ↔ ∃ p : MvPolynomial σ F, p.totalDegree ≤ d ∧ ∀ x, eval x p = w x := by
  rw [code, Submodule.mem_map]
  simp only [mem_restrictTotalDegree, funext_iff, LinearMap.pi_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval]

end Cslib.CodingTheory.ReedMuller
