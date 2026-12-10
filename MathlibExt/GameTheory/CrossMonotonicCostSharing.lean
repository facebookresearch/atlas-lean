/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cross-monotonic cost-sharing schemes

A cost-sharing scheme for a cost-sharing game `c` on a finite agent type assigns to each coalition
`S` and each agent `j ∈ S` a share `ξ(S, j)`. It is `γ`-budget-balanced if
`γ c(S) ≤ ∑_{j ∈ S} ξ(S, j) ≤ c(S)` for every coalition `S`, and cross-monotonic if
`ξ(S, j) ≥ ξ(T, j)` whenever `j ∈ S ⊆ T`. For such a scheme, the shares `ξ(A, ·)` of the grand
coalition lie in the `γ`-core of `c`, and for `γ = 1` the shares `ξ(S, ·)` of every coalition `S`
lie in the core of the game restricted to `S`.

## Main definitions

* `MathlibExt.GameTheory.CrossMonotonicCostSharing.CostSharingScheme`
* `MathlibExt.GameTheory.CrossMonotonicCostSharing.CostSharingScheme.IsBudgetBalanced`
* `MathlibExt.GameTheory.CrossMonotonicCostSharing.CostSharingScheme.IsCrossMonotonic`

## Main results

* `CostSharingScheme.isGammaCore_of_isCrossMonotonic`: a cross-monotonic scheme induces
  approximate-core allocations.

## Implementation notes

A scheme gives shares only to the members of each coalition: `ξ.share S` is a function on the
members of `S`. The restriction `restrict c S` of a game `c` to a coalition `S` is the game on the
members of `S` with the same costs.

## References

* N. Immorlica, M. Mahdian and V. S. Mirrokni, "Limitations of cross-monotonic cost-sharing
  schemes", ACM Transactions on Algorithms 4 (2008), 1–25.
-/

@[expose] public section

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.ApproximateCore

namespace MathlibExt.GameTheory.CrossMonotonicCostSharing

variable {Agent : Type*}

/-- **Cost-sharing scheme.** A *cost-sharing scheme* $\xi$ for a cost-sharing game on a set $A$ of
agents assigns to each finite coalition $S \subseteq A$ and each agent $j \in S$ a real share
$\xi(S, j)$. When $A$ is finite, every coalition is finite.

Source: introduced here, for the cost-sharing scheme of N. Immorlica, M. Mahdian and
V. S. Mirrokni, "Limitations of cross-monotonic cost-sharing schemes", ACM Transactions on
Algorithms 4 (2008), 1–25 (read in the authors' copy as posted by N. Immorlica, whose numbering
this follows), Section 2, Definition 2.1, which is stated there for nonnegative shares, set to $0$
for the agents outside the coalition. Also K. Jain and M. Mahdian, "Cost sharing", in N. Nisan,
T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
University Press, 2007 (not read), and H. Moulin and S. Shenker, "Strategyproof sharing of
submodular costs: budget balance versus efficiency", Economic Theory 18 (2001), 511–533 (not
read). -/
structure CostSharingScheme (Agent : Type*) where
  -- The share `ξ(S, j)` of each member `j` of each coalition `S`.
  share : (S : Finset Agent) → S → ℝ

namespace CostSharingScheme

/-- **Budget-balanced cost-sharing scheme.** For $\gamma \in \mathbb{R}$, a cost-sharing scheme
$\xi$ for a cost-sharing game $c$ on a set $A$ of agents is *$\gamma$-budget-balanced* if
$$\gamma\, c(S) \le \sum_{j \in S} \xi(S, j) \le c(S)$$
for every finite coalition $S \subseteq A$. When $A$ is finite, every coalition is finite.

Source: introduced here, for the budget balance of N. Immorlica, M. Mahdian and V. S. Mirrokni,
"Limitations of cross-monotonic cost-sharing schemes", ACM Transactions on Algorithms 4 (2008),
1–25 (read in the authors' copy as posted by N. Immorlica, whose numbering this follows),
Section 2, Definition 2.2, which is stated there for nonnegative costs and shares. Also K. Jain
and M. Mahdian, "Cost sharing", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007 (not read). -/
def IsBudgetBalanced (ξ : CostSharingScheme Agent) (c : CoopGame Agent) (γ : ℝ) : Prop :=
  ∀ S : Finset Agent,
    γ * c.charFun (S : Set Agent) ≤ ∑ j : S, ξ.share S j ∧ ∑ j : S, ξ.share S j ≤ c.charFun S

/-- **Cross-monotonic cost-sharing scheme.** A cost-sharing scheme $\xi$ on a set $A$ of agents is
*cross-monotonic* if $\xi(S, j) \ge \xi(T, j)$ whenever $j \in S \subseteq T \subseteq A$ for finite
coalitions $S$ and $T$: an agent's share never increases as the coalition grows. When $A$ is
finite, every coalition is finite.

Source: introduced here, for the cross-monotonicity of N. Immorlica, M. Mahdian and
V. S. Mirrokni, "Limitations of cross-monotonic cost-sharing schemes", ACM Transactions on
Algorithms 4 (2008), 1–25 (read in the authors' copy as posted by N. Immorlica, whose numbering
this follows), Section 2, Definition 2.4, which is stated there for nonnegative shares, as
$\xi(i, S) \ge \xi(i, S \cup T)$ for all coalitions $S, T$ and $i \in S$. Also H. Moulin and
S. Shenker, "Strategyproof sharing of submodular costs: budget balance versus efficiency",
Economic Theory 18 (2001), 511–533 (not read). -/
def IsCrossMonotonic (ξ : CostSharingScheme Agent) : Prop :=
  ∀ (S T : Finset Agent) (h : S ⊆ T) (j : S), ξ.share T ⟨j, h j.2⟩ ≤ ξ.share S j

end CostSharingScheme

-- The restriction of a game to a coalition `S`: the game on the members of `S` whose cost of a
-- coalition of members is its cost in the original game.
def restrict (c : CoopGame Agent) (S : Finset Agent) : CoopGame S where
  charFun T := c.charFun (Subtype.val '' T)
  empty := by simp [c.empty]

namespace CostSharingScheme

-- The shares of a coalition `T ⊆ S` in `S` sum to at most those of `T` in `T`.
theorem sum_share_le_of_subset {ξ : CostSharingScheme Agent} (hcm : ξ.IsCrossMonotonic)
    {S T : Finset Agent} (hTS : T ⊆ S) :
    ∑ j : T, ξ.share S ⟨j, hTS j.2⟩ ≤ ∑ j : T, ξ.share T j :=
  Finset.sum_le_sum fun j _ => hcm T S hTS j

-- For every coalition `S`, the shares `ξ(S, ·)` lie in the `γ`-core of the restriction of `c` to
-- `S`.
theorem isGammaCore_restrict {c : CoopGame Agent} {γ : ℝ} {ξ : CostSharingScheme Agent}
    (hbb : ξ.IsBudgetBalanced c γ) (hcm : ξ.IsCrossMonotonic) (S : Finset Agent) :
    IsGammaCore (restrict c S) γ (ξ.share S) := by
  have himage : Subtype.val '' (Set.univ : Set S) = (S : Set Agent) := by
    rw [Set.image_univ, Subtype.range_coe]
  refine ⟨?_, fun T => ?_⟩
  · change γ * c.charFun (Subtype.val '' Set.univ) ≤ _
    rw [himage]
    exact (hbb S).1
  · let T' : Finset Agent := T.map (Function.Embedding.subtype _)
    have hT'S : T' ⊆ S := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
      exact y.2
    have hval : Subtype.val '' (T : Set S) = (T' : Set Agent) := by
      ext x
      simp [T']
    change ∑ j ∈ T, ξ.share S j ≤ c.charFun (Subtype.val '' (T : Set S))
    rw [hval]
    have hsum : ∑ j ∈ T, ξ.share S j = ∑ j : T', ξ.share S ⟨j, hT'S j.2⟩ := by
      refine Finset.sum_bij' (fun j hj => ⟨j.1, Finset.mem_map_of_mem _ hj⟩)
        (fun k _ => ⟨k.1, hT'S k.2⟩) (fun _ _ => Finset.mem_univ _) (fun k _ => ?_)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      obtain ⟨y, hy, hyk⟩ := Finset.mem_map.1 k.2
      have : (⟨k.1, hT'S k.2⟩ : S) = y := Subtype.ext (by simpa using hyk.symm)
      rw [this]
      exact hy
    rw [hsum]
    exact (sum_share_le_of_subset hcm hT'S).trans (hbb T').2

/-- **Cross-monotonic schemes induce approximate-core allocations.** Let $\xi$ be a
$\gamma$-budget-balanced cross-monotonic cost-sharing scheme for a cost-sharing game $c$ on a
finite set $A$ of agents. Then the vector $(\xi(A, j))_{j \in A}$ lies in the $\gamma$-core of $c$.
Moreover, if $\gamma = 1$, then $(\xi(A, j))_{j \in A}$ is a core allocation, and so is
$(\xi(S, j))_{j \in S}$ for every coalition $S \subseteq A$, in the game on the agents of $S$ with
the costs $c(T)$ of the coalitions $T \subseteq S$.

Source's version: the source states that every $\alpha$-budget-balanced cross-monotonic
cost-sharing scheme is in the $\alpha$-core, for nonnegative costs and shares, the shares
$\xi(\cdot, S)$ of every coalition $S$ being $\alpha$-budget-balanced and charging no
$T \subseteq S$ more than $C(T)$.

Source: derived here, for the approximate-core property of cross-monotonic schemes of
N. Immorlica, M. Mahdian and V. S. Mirrokni, "Limitations of cross-monotonic cost-sharing
schemes", ACM Transactions on Algorithms 4 (2008), 1–25 (read in the authors' copy as posted by
N. Immorlica, whose numbering this follows), Section 2, the remark after Definition 2.4 (p. 4),
with Definition 2.3, which is stated there for nonnegative costs and shares. Also K. Jain and
M. Mahdian, "Cost sharing", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007 (not read). -/
theorem isGammaCore_of_isCrossMonotonic [Fintype Agent] {c : CoopGame Agent} {γ : ℝ}
    {ξ : CostSharingScheme Agent} (hbb : ξ.IsBudgetBalanced c γ) (hcm : ξ.IsCrossMonotonic) :
    IsGammaCore c γ (fun j => ξ.share univ ⟨j, mem_univ j⟩) ∧
      (γ = 1 → ∀ S : Finset Agent, IsGammaCore (restrict c S) 1 (ξ.share S)) := by
  have huniv : ∀ f : ↥(univ : Finset Agent) → ℝ, ∑ j : (univ : Finset Agent), f j =
      ∑ j, f ⟨j, mem_univ j⟩ := fun f =>
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv mem_univ) _ _ fun _ => rfl
  refine ⟨⟨?_, fun S => ?_⟩, fun hγ S => hγ ▸ isGammaCore_restrict hbb hcm S⟩
  · have h := (hbb univ).1
    rwa [coe_univ, huniv] at h
  · calc ∑ j ∈ S, ξ.share univ ⟨j, mem_univ j⟩
        = ∑ j : S, ξ.share univ ⟨j, subset_univ S j.2⟩ :=
          (Finset.sum_coe_sort S fun j => ξ.share univ ⟨j, mem_univ j⟩).symm
      _ ≤ ∑ j : S, ξ.share S j := sum_share_le_of_subset hcm (subset_univ S)
      _ ≤ c.charFun (S : Set Agent) := (hbb S).2

end CostSharingScheme

end MathlibExt.GameTheory.CrossMonotonicCostSharing
