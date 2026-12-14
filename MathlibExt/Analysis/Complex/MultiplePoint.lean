/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Multiple points of a pole hypersurface

A point `p` of a set `V ⊆ ℂ^d` is a multiple point with `n` sheets if, near `p`, `V` is the union of
`n` distinct smooth complex hypersurface germs through `p`, each the zero set of a holomorphic
function with nonzero differential at `p`; it is transverse if these differentials are linearly
independent, which forces `n ≤ d`.

## References

[R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 10.1 and the conventions following it, pp. 307–308; Definition C.14,
p. 510)][pemantle2024acsv]
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.Complex.MultiplePoint

variable {d : ℕ}

/-- **Multiple point of a hypersurface.** Let `V ⊆ ℂ^d`, `p ∈ ℂ^d` and `n` a natural number. The
point `p` is a multiple point of `V` with `n` sheets if `p ∈ V` and there are functions
`Q₁, …, Qₙ : ℂ^d → ℂ`, each holomorphic (analytic) at `p` with `Qᵢ(p) = 0` and nonzero differential
`dQᵢ(p)`, such that the zero-set germs of the `Qᵢ` at `p` are pairwise distinct and the germ of `V`
at `p` is their union: there is a neighbourhood `U` of `p` with
`U ∩ V = (U ∩ {Q₁ = 0}) ∪ ⋯ ∪ (U ∩ {Qₙ = 0})`, and then so does every smaller neighbourhood.
The zero sets `{Qᵢ = 0}` are the sheets. With `n = 1` the condition says that `V` is near `p` the
zero set of one function holomorphic at `p` with nonzero differential there, which is how a
smooth point of `V` is a multiple point with one sheet. The definition does not need `V` to be
an analytic hypersurface.

The source asks for complex manifolds `V₁, …, Vₙ`; taking them to be smooth hypersurface germs
through `p`, given by defining functions as in its Definition C.14, with distinct sheets each
counted once, is the convention here.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 10.1 and the conventions following it, pp. 307–308; Definition C.14,
p. 510)][pemantle2024acsv]. -/
def IsMultiplePoint (V : Set (Fin d → ℂ)) (p : Fin d → ℂ) (n : ℕ) : Prop :=
  p ∈ V ∧ ∃ Q : Fin n → (Fin d → ℂ) → ℂ,
    (∀ i, AnalyticAt ℂ (Q i) p ∧ Q i p = 0 ∧ fderiv ℂ (Q i) p ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ ({z | Q i z = 0} =ᶠ[𝓝 p] {z | Q j z = 0})) ∧
    V =ᶠ[𝓝 p] ⋃ i, {z | Q i z = 0}

/-- **Transverse multiple point of a hypersurface.** Let `V ⊆ ℂ^d`, `p ∈ ℂ^d` and `n` a natural
number. The point `p` is a transverse multiple point of `V` with `n` sheets if `p ∈ V` and there are
functions `Q₁, …, Qₙ : ℂ^d → ℂ` as in `IsMultiplePoint` (each holomorphic at `p` with `Qᵢ(p) = 0`
and `dQᵢ(p) ≠ 0`, pairwise distinct zero-set germs at `p`, and the germ of `V` at `p` their union)
whose differentials `dQ₁(p), …, dQₙ(p)` are linearly independent in the dual space
`(ℂ^d)* = ℂ^d →L[ℂ] ℂ`. These differentials span the conormal lines of the sheets.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Definition 10.1 and the conventions following it, pp. 307–308; Definition C.14,
p. 510)][pemantle2024acsv]. -/
def IsTransverseMultiplePoint (V : Set (Fin d → ℂ)) (p : Fin d → ℂ) (n : ℕ) : Prop :=
  p ∈ V ∧ ∃ Q : Fin n → (Fin d → ℂ) → ℂ,
    (∀ i, AnalyticAt ℂ (Q i) p ∧ Q i p = 0 ∧ fderiv ℂ (Q i) p ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ ({z | Q i z = 0} =ᶠ[𝓝 p] {z | Q j z = 0})) ∧
    V =ᶠ[𝓝 p] (⋃ i, {z | Q i z = 0}) ∧
    LinearIndependent ℂ (fun i => fderiv ℂ (Q i) p)

/-- **A transverse multiple point is a multiple point.** Let `V ⊆ ℂ^d`, `p ∈ ℂ^d` and `n` a natural
number. If `p` is a transverse multiple point of `V` with `n` sheets, then `p` is a multiple point
of `V` with `n` sheets.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(the conventions following Definition 10.1, p. 308)][pemantle2024acsv]. -/
theorem IsTransverseMultiplePoint.isMultiplePoint {V : Set (Fin d → ℂ)} {p : Fin d → ℂ} {n : ℕ}
    (h : IsTransverseMultiplePoint V p n) : IsMultiplePoint V p n := by
  obtain ⟨hp, Q, hQ, hne, hV, -⟩ := h
  exact ⟨hp, Q, hQ, hne, hV⟩

/-- **A transverse multiple point has at most `d` sheets.** Let `V ⊆ ℂ^d`, `p ∈ ℂ^d` and `n` a
natural number. If `p` is a transverse multiple point of `V` with `n` sheets, then `n ≤ d`.

The source builds this bound into its convention ("No point with `n > d` is considered a
transverse multiple point"); here it is derived from the linear independence of `n` vectors in
the `d`-dimensional dual space.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(the conventions following Definition 10.1, p. 308)][pemantle2024acsv]. -/
theorem IsTransverseMultiplePoint.le {V : Set (Fin d → ℂ)} {p : Fin d → ℂ} {n : ℕ}
    (h : IsTransverseMultiplePoint V p n) : n ≤ d := by
  obtain ⟨-, Q, -, -, -, hli⟩ := h
  have hdim : Module.finrank ℂ ((Fin d → ℂ) →L[ℂ] ℂ) = d := by
    rw [(LinearMap.toContinuousLinearMap : ((Fin d → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).symm.finrank_eq]
    simp
  simpa [hdim] using hli.fintype_card_le_finrank

end MathlibExt.Analysis.Complex.MultiplePoint
