/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The logic MS of distance spaces

The logic MS speaks about regions of a distance space: its terms denote regions, built from
region variables and nominals with Boolean operations and distance operators such as "somewhere
at distance less than a", and its formulas compare such regions by inclusion. A formula is
satisfiable when it is true in some model over a metric space.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic
public import MathlibExt.Logic.SpatialDistanceLogic

@[expose] public section

namespace MathlibExt.Logic.DistanceSpaceMSWanted

open SpatialDistanceLogic

universe u v w

/-!
Source: O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of metric
spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003,
https://doi.org/10.1145/635499.635504 (the original definition of MS); R. Kontchakov,
A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in *Handbook
of Spatial Logics*, Springer, 2007, pp. 497–564, https://doi.org/10.1007/978-1-4020-5587-4_9,
Sections 3.1 (metric and distance spaces) and 3.3 (logics of distance spaces, the logic MS).

Distance spaces, models and the MS syntax are reused from `SpatialDistanceLogic`: a distance
space is a nonempty type with a nonnegative distance vanishing exactly on the diagonal
(`DistanceSpace`), metric when also symmetric with the triangle inequality
(`DistanceSpace.IsMetric`); a model (`Model`) assigns a region to each variable and a point to
each nominal; terms (`Term`) are variables, nominals, complements, intersections and distance
operators (`DistanceTest`: exact, less, greater, and annulus bounds `a < b`) over nonnegative
rational bounds; formulas (`Formula`) are Boolean combinations of inclusion atoms. The
structure below specifies term denotation, formula truth and metric satisfiability; the
`def_wanted` is its realization.
-/

/-- The semantics of the logic MS for region variables in `V` and nominals in `N`: how terms
denote regions of a model (`denote`), when formulas hold (`holds`), and which formulas are
satisfiable in a model based on a metric space (`satisfiable`). Variables denote their assigned
regions, nominals their singletons, complements and intersections are set operations, and each
distance operator collects the points with a witness in the region at a distance meeting its
bounds, both annulus bounds on the same witness; inclusion atoms hold exactly for included
regions, and negation and conjunction are Boolean. -/
structure MSLogicSemantics (V : Type u) (N : Type v) where
  /-- Region denotation of terms in a model. -/
  denote : {X : Type w} → Model V N X → Term V N → Set X
  /-- Variables denote their assigned regions. -/
  denote_var : ∀ {X : Type w} (M : Model V N X) (p : V), denote M (.var p) = M.region p
  /-- Nominals denote their singletons. -/
  denote_nominal : ∀ {X : Type w} (M : Model V N X) (i : N),
    denote M (.nominal i) = {M.point i}
  /-- Complements denote set complements. -/
  denote_compl : ∀ {X : Type w} (M : Model V N X) (t : Term V N),
    denote M (.compl t) = (denote M t)ᶜ
  /-- Intersections denote set intersections. -/
  denote_inter : ∀ {X : Type w} (M : Model V N X) (t s : Term V N),
    denote M (.inter t s) = denote M t ∩ denote M s
  /-- Each distance operator collects the points with a witness in the region at a distance
  meeting its bounds; the annulus tests both bounds on the same witness. -/
  denote_somewhere : ∀ {X : Type w} (M : Model V N X) (q : DistanceTest) (t : Term V N),
    denote M (.somewhere q t) = {x | ∃ y ∈ denote M t, q.Holds (M.space.dist x y)}
  /-- The dual operator holds at exactly the points all of whose `q`-distant witnesses lie in
  the region; it follows from complement and distance denotation. -/
  denote_everywhere : ∀ {X : Type w} (M : Model V N X) (q : DistanceTest) (t : Term V N)
    (x : X), x ∈ denote M (Term.everywhere q t) ↔
    ∀ y, q.Holds (M.space.dist x y) → y ∈ denote M t
  /-- Truth of formulas in a model. -/
  holds : {X : Type w} → Model V N X → Formula V N → Prop
  /-- Inclusion atoms hold exactly for included regions. -/
  holds_subset : ∀ {X : Type w} (M : Model V N X) (t s : Term V N),
    holds M (.subset t s) ↔ denote M t ⊆ denote M s
  /-- Negation is Boolean. -/
  holds_neg : ∀ {X : Type w} (M : Model V N X) (φ : Formula V N),
    holds M (.neg φ) ↔ ¬ holds M φ
  /-- Conjunction is Boolean. -/
  holds_conj : ∀ {X : Type w} (M : Model V N X) (φ ψ : Formula V N),
    holds M (.conj φ ψ) ↔ holds M φ ∧ holds M ψ
  /-- Satisfiability in a model based on a metric space. -/
  satisfiable : Formula V N → Prop
  /-- A formula is satisfiable iff it holds in some model over a metric space. -/
  satisfiable_iff : ∀ (φ : Formula V N),
    satisfiable φ ↔ ∃ (X : Type w) (M : Model V N X), M.space.IsMetric ∧ holds M φ

/--
**The logic MS of distance spaces.** For region variables in `V` and nominals in `N`, the
realization of `MSLogicSemantics`: term denotation, formula truth and metric satisfiability
satisfying the defining clauses. Terms are region variables, nominal singletons, complements,
intersections and the four distance operators `∃^{=a}`, `∃^{<a}`, `∃^{>a}` and `∃^{<b}_{>a}`
over nonnegative rational bounds with `a < b` for the annulus, each collecting the points with
a witness in the region at a qualifying distance (both annulus bounds on the same witness),
with duals `∀^{=a}`, `∀^{<a}`, … as usual; atomic formulas `τ₁ ⊑ τ₂` hold iff the regions are
included, formulas are Boolean combinations, and a formula is satisfiable iff it holds in some
model over a metric space.

Sources: O. Kutz, F. Wolter, H. Sturm, N.-Y. Suzuki and M. Zakharyaschev, "Logics of metric
spaces", *ACM Transactions on Computational Logic* 4(2):260–294, 2003,
https://doi.org/10.1145/635499.635504; R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev,
"Spatial logic + temporal logic = ?", in *Handbook of Spatial Logics*, Springer, 2007,
pp. 497–564, https://doi.org/10.1007/978-1-4020-5587-4_9, Sections 3.1 and 3.3.
-/
public def_wanted msLogicSemantics (V : Type u) (N : Type v) : MSLogicSemantics V N

end MathlibExt.Logic.DistanceSpaceMSWanted
