/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Supercritical trade-offs in proof complexity

Supercriticality compares constrained refutations with the optimal unrestricted refutations
of all unsatisfiable formulas having the same number of variables. Size-depth trade-offs
use an explicit additive allowance above minimum size; allowance zero means exact minimization.
The page specifies no particular rate for this allowance. Asymptotics concern families whose
number of distinct variables tends to infinity, uniformly over all eligible refutations.
Formula size is the sum of clause widths, counting distinct literals within each clause.

General refutations retain the existing resolution checker and certify the depth of each
line using earlier premises. Size counts each list entry once, even when later lines use it
several times as a premise. Weakening permits any added literals, as in the prerequisite;
variable counts always concern the input formula. Tree-like size instead uses
`CNF.ResolutionTree.proofSize`.

Sources: A. A. Razborov, *A new kind of tradeoffs in propositional proof complexity*,
Journal of the ACM 63 (2016); S. F. de Rezende, N. Fleming, D. Janett, J. Nordström and
S. Pang, *Truly supercritical trade-offs for resolution, cutting planes, monotone circuits,
and Weisfeiler-Leman*, STOC (2025), https://arxiv.org/abs/2411.14267.
-/

@[expose] public section

namespace MathlibExt.Logic.SupercriticalTradeoffsWanted

open Cslib.Logic.LegacyPL
open Filter

/-- A resolution step with its exact depth: input depth is zero, and each inference adds one
to the maximum depth of its premises. -/
def IsDepthAnnotatedStep (F : CNF) (earlier : List (CNFClause × ℕ))
    (line : CNFClause × ℕ) : Prop :=
  (line.1 ∈ F ∧ line.2 = 0) ∨
    (∃ x : ℕ, ∃ left ∈ earlier, ∃ right ∈ earlier,
      (x, true) ∈ left.1 ∧ (x, false) ∈ right.1 ∧
      line.1 = CNFClause.resolvent x left.1 right.1 ∧
      line.2 = max left.2 right.2 + 1) ∨
    (∃ parent ∈ earlier, (∀ literal ∈ parent.1, literal ∈ line.1) ∧
      line.2 = parent.2 + 1)

/-- A refutation accepted by the prerequisite checker, together with certified line depths. -/
def IsDepthAnnotatedRefutation (F : CNF) (π : List (CNFClause × ℕ)) : Prop :=
  F.IsResolutionRefutation (π.map Prod.fst) ∧
    ∀ i (hi : i < π.length), IsDepthAnnotatedStep F (π.take i) π[i]

/-- General resolution refutations with depth certificates. -/
abbrev Refutation (F : CNF) :=
  {π : List (CNFClause × ℕ) // IsDepthAnnotatedRefutation F π}

/-- The number of lines of a general refutation. -/
def refutationSize {F : CNF} (π : Refutation F) : ℕ := π.val.length

/-- The longest inference path in a general refutation, counting inference edges. -/
def refutationDepth {F : CNF} (π : Refutation F) : ℕ :=
  (π.val.map Prod.snd).foldr max 0

/-- Formula size: the sum of the widths of its clauses. -/
def formulaSize (F : CNF) : ℕ := (F.map CNFClause.width).sum

/-- A refutation minimizes a complexity measure among all refutations of its formula. -/
def Minimizes (μ : (F : CNF) → Refutation F → ℕ) (F : CNF)
    (π : Refutation F) : Prop :=
  ∀ ρ : Refutation F, μ F π ≤ μ F ρ

/-- Minimizing `μ₁` forces `μ₂` above its unrestricted worst-case benchmark on the same
number of variables: every comparison formula has an available refutation with smaller `μ₂`.
The existence clause excludes vacuous minimization over an empty collection of refutations. -/
def IsSupercriticalTradeoff (μ₁ μ₂ : (F : CNF) → Refutation F → ℕ) (F : CNF) : Prop :=
  ¬ CNFSat F ∧ (∃ π : Refutation F, Minimizes μ₁ F π) ∧
    ∀ π : Refutation F, Minimizes μ₁ F π →
      ∀ G : CNF, ¬ CNFSat G → G.vars.card = F.vars.card →
        ∃ ρ : Refutation G, μ₂ G ρ < μ₂ F π

/-- Size at most the minimum refutation size plus the specified additive allowance. -/
def NearMinimumSize {F : CNF} (allowance : ℕ) (π : Refutation F) : Prop :=
  ∀ ρ : Refutation F, refutationSize π ≤ refutationSize ρ + allowance

/-- Uniform `ω` depth growth relative to a baseline, with eligible small refutations at every
index and an unbounded number of formula variables. -/
def UniformlySuperlinearDepth (family : ℕ → CNF) (allowance : ℕ → ℕ)
    (baseline : CNF → ℕ) : Prop :=
  Tendsto (fun k ↦ (family k).vars.card) atTop atTop ∧
    (∀ k, ∃ π : Refutation (family k), NearMinimumSize (allowance k) π) ∧
    ∀ c : ℕ, ∀ᶠ k in atTop, ∀ π : Refutation (family k),
      NearMinimumSize (allowance k) π → c * baseline (family k) < refutationDepth π

/-- A supercritical size-depth trade-off: all sufficiently small refutations have depth
`ω(n)`, where `n` counts distinct formula variables. -/
def IsSupercriticalSizeDepthTradeoff (family : ℕ → CNF) (allowance : ℕ → ℕ) : Prop :=
  UniformlySuperlinearDepth family allowance (fun F ↦ F.vars.card)

/-- A truly supercritical size-depth trade-off: the depth is `ω(S(F))`, with formula size
fixed as the sum of clause widths. -/
def IsTrulySupercriticalSizeDepthTradeoff (family : ℕ → CNF)
    (allowance : ℕ → ℕ) : Prop :=
  UniformlySuperlinearDepth family allowance formulaSize

/-- The depth of a tree-like derivation: input depth zero, with each resolution or weakening
inference contributing one edge. -/
def treeDepth {F : CNF} : {C : CNFClause} → F.ResolutionTree C → ℕ
  | _, .ax _ => 0
  | _, .resolve _ left right _ _ => max (treeDepth left) (treeDepth right) + 1
  | _, .weaken parent _ => treeDepth parent + 1

/-- The decision-tree benchmark underlying supercritical trade-offs: every unsatisfiable CNF
on `n` distinct variables has a tree-like resolution refutation of depth at most `n` and size
at most `2^(n+1) - 1`, hence strictly less than `2^(n+1)`. These are existential bounds.
The definitions above state supercriticality, its size-depth specialization, and the truly
supercritical refinement using the fixed formula-size convention.

Sources: A. A. Razborov, *A new kind of tradeoffs in propositional proof complexity*,
Journal of the ACM 63 (2016); S. F. de Rezende, N. Fleming, D. Janett, J. Nordström and
S. Pang, *Truly supercritical trade-offs for resolution, cutting planes, monotone circuits,
and Weisfeiler-Leman*, STOC (2025), https://arxiv.org/abs/2411.14267. -/
public def_wanted decisionTreeRefutation (F : CNF) (hF : ¬ CNFSat F) :
  {t : F.ResolutionTree [] //
    treeDepth t ≤ F.vars.card ∧ t.proofSize ≤ 2 ^ (F.vars.card + 1) - 1}

end MathlibExt.Logic.SupercriticalTradeoffsWanted
