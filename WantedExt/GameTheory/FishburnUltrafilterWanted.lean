/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation Filter

/-- **Fishburn's infinite-electorate escape from Arrow's theorem.** For infinitely many voters
and at least three alternatives, each ultrafilter defines a social welfare function on
unrestricted strict preference profiles: society prefers `a` to `b` exactly when the set of
voters preferring `a` to `b` belongs to the ultrafilter. The resulting strict total order
satisfies weak Pareto and independence of irrelevant alternatives. The rule is dictatorial
if and only if the ultrafilter is principal. Every free ultrafilter, meaning one unequal to
`pure v` for every voter `v`, therefore gives a nondictatorial rule; such an ultrafilter exists
on the infinite electorate.

Source: Peter C. Fishburn, "Arrow's Impossibility Theorem: Concise Proof and Infinite Voters",
Journal of Economic Theory 2 (1970), 103–106. -/
public theorem_wanted fishburn_ultrafilter_aggregation
    {Alt Voter : Type*} [Infinite Voter]
    (hAlt : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c) (u : Ultrafilter Voter) :
    (∀ (p : Profile Alt Voter) (a b : Alt),
      (aggregate u p).lt a b ↔ {v | (p v).lt a b} ∈ u) ∧
    IsPareto (aggregate (A := Alt) u) ∧
    IsIIA (aggregate (A := Alt) u) ∧
    (IsDictatorial (aggregate (A := Alt) u) ↔ ∃ v : Voter, u = pure v) ∧
    ((∀ v : Voter, u ≠ pure v) → ¬ IsDictatorial (aggregate (A := Alt) u)) ∧
    ∃ w : Ultrafilter Voter, (∀ v : Voter, w ≠ pure v) ∧
      IsPareto (aggregate (A := Alt) w) ∧ IsIIA (aggregate (A := Alt) w) ∧
      ¬ IsDictatorial (aggregate (A := Alt) w)

end MetaMathlibExt
