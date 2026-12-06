/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.LogitLapnetEntry

@[expose] public section

namespace WantedExt.Biology.LogitLapnetEntryWanted

open Matrix
open MathlibExt.Probability.Statistics.LogitLapnet

/-- **Entry point of the Laplacian-net logistic regularization path.**
For a finite binary clinical response and expression matrix `X`, a simple unweighted gene
network with degrees at least one, `λ ≥ 0` and `0 < α ≤ 1`, zero globally minimizes the summed
Logit-Lapnet objective exactly when `λ ≥ λ₀ = ‖Xᵀ(y - 1/2)‖∞ / α`. Thus zero can be chosen
on the path at and above entry, and every minimizer below entry is nonzero. The threshold is
bounded by `(2 * ‖Xᵀy‖∞ + ‖Xᵀ1‖∞) / (2 * α)` and weakly increases as positive `α` decreases.
At zero penalty and zero threshold, zero need not be the only minimizer.

The result holds for arbitrary `X`, hence in particular for standardized expression values.
There is no free intercept. The existing `objective` uses coefficients `λ * α` and
`λ * (1 - α)` and `Network.normalizedEnergy`, with each undirected edge listed once and each
endpoint divided by its own square-root degree. The second denominator is `√d_v`, correcting
the source's printed `√d_u` in accordance with its normalized Laplacian in equation (2).
The norm on `Fin p → ℝ` is the sup norm, and `Xᵀ *ᵥ 1` is the sum of transposed design rows.

Source: W. Zhang, Y.-W. Wan, G. I. Allen, K. Pang, M. L. Anderson and Z. Liu,
"Molecular pathway identification using biological network-regularized logistic models",
BMC Genomics (2013), Methods, equations (1)–(4) and Lemma 2,
https://doi.org/10.1186/1471-2164-14-S8-S7. -/
theorem_wanted isMinOn_zero_iff_entry_and_path {n p k : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (G : Network p k)
    (hweight : ∀ e, G.weight e = 1)
    (hloop : ∀ e, G.tail e ≠ G.head e)
    (hsimple : ∀ e f,
      (G.tail e = G.tail f ∧ G.head e = G.head f) ∨
        (G.tail e = G.head f ∧ G.head e = G.tail f) → e = f)
    (hdegree : ∀ v, 1 ≤ EndpointMapMultigraph.weightedDegree G.tail G.head
      (fun e => (G.weight e : ℝ)) v)
    (lam α : ℝ) (hlam : 0 ≤ lam) (hα : 0 < α) (hα' : α ≤ 1) :
    let lam₀ := ‖nullScore X y‖ / α
    (IsMinOn (objective G X y (lam * α) (lam * (1 - α))) Set.univ 0 ↔ lam₀ ≤ lam) ∧
      (0 < lam → lam < lam₀ → ∀ β : Fin p → ℝ,
        IsMinOn (objective G X y (lam * α) (lam * (1 - α))) Set.univ β → β ≠ 0) ∧
      (lam₀ ≤ (2 * ‖Xᵀ *ᵥ y‖ + ‖Xᵀ *ᵥ (1 : Fin n → ℝ)‖) / (2 * α)) ∧
      (∀ α' : ℝ, 0 < α' → α' ≤ α → lam₀ ≤ ‖nullScore X y‖ / α')

end WantedExt.Biology.LogitLapnetEntryWanted
