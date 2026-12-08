/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ProjectedElementaryModesWanted

/-!
# Elementary flux patterns

Elementary flux patterns are recovered by filtering the supports of projected cone elementary modes.
-/

@[expose] public section

namespace WantedExt.Biology.ElementaryFluxPatternsWanted

open WantedExt.Biology.ProjectedElementaryModesWanted

/-- A flux pattern is a nonempty support of a feasible projected flux. -/
def IsFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  F.Nonempty ∧ ∃ x ∈ projectedFluxCone S, Function.support x = F

/-- An elementary flux pattern cannot be a union of flux patterns each different from itself. -/
def IsElementaryFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  IsFluxPattern S F ∧
    ¬ ∃ A : Set (Set (Fin p)),
      (∀ G ∈ A, IsFluxPattern S G ∧ G ≠ F) ∧ ⋃₀ A = F

/-- A projected cone elementary mode is a nonzero representative of an extreme ray of the
projected flux cone. -/
def IsProjectedConeElementaryMode {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x : Fin p → ℝ) : Prop :=
  x ≠ 0 ∧ IsExtreme ℝ (projectedFluxCone S)
    ((fun a : ℝ => a • x) '' Set.Ici 0)

/-- Consider a finite metabolic network with irreversible reactions only, its flux cone $C$, and the
projection $P_X(C)$ onto a subnetwork of interesting reactions. A *flux pattern* is a nonempty set
of subnetwork reactions that equals the support (restricted to the subnetwork) of some steady-state
flux vector of the whole network; an *elementary flux pattern* (EFP) is a flux pattern that is not a
union of flux patterns each different from it. If $\mathcal{E}$ is the set of EFPs and $\mathcal{J}$
the set of ProCEMs, the nonzero vectors $u$ whose ray $\{au : a \ge 0\}$ is an extreme ray of the
pointed cone $P_X(C)$, then $\mathcal{E} \subseteq \{\operatorname{supp}(u) : u \in \mathcal{J}\}$.
So every EFP is recovered from the ProCEMs. Given the ProCEMs, the EFPs are obtained by discarding
every ProCEM support that is a union of other ProCEM supports: a set $F$ of subnetwork reactions is
an EFP if and only if $F = \operatorname{supp}(u)$ for some $u \in \mathcal{J}$ and $F$ is not a
union of sets $\operatorname{supp}(v)$, $v \in \mathcal{J}$, each different from $F$.

The source compares ProCEMs with EFPs (Results and Discussion, "Mathematical Relationships among
PEMs, EFPs and ProCEMs"): "Firstly, ProCEMs can tell us about the flux ratio of different reactions
in an elementary mode, while EFPs can only tell us whether the reaction has a non-zero value in that
mode. Secondly, enumeration of ProCEMs may result in modes which cannot be obtained by EFP
analysis."

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 2 and Algorithm 1 (Table 2),
doi:10.1186/1748-7188-7-17. -/
theorem_wanted isElementaryFluxPattern_iff_extremeRay_support {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (F : Set (Fin p)) :
    IsElementaryFluxPattern S F ↔
      F ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧
      ¬ ∃ A : Set (Set (Fin p)),
        (∀ G ∈ A,
          G ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧ G ≠ F) ∧
        ⋃₀ A = F

end WantedExt.Biology.ElementaryFluxPatternsWanted
