/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Evolution flows of differential dynamic logic

The continuous part of the dL transition semantics: a flow of an ODE system over a duration
`r ≥ 0` that stays in the evolution domain. The equations are tested within `[0, r]`, so only
the restriction of a flow to that interval matters.

Sources: A. Platzer, Differential Dynamic Logic for Hybrid Systems, Journal of Automated
Reasoning 41(2) (2008) 143–189 (https://symbolaris.com/pub/freedL.pdf), Definition 5.
-/

@[expose] public section

namespace Cslib.DL

universe u

/-- **Evolution flow.** A flow of the ODE system `sys` from `s` to `t` over duration `r`
with evolution domain `Q`: `r ≥ 0`; `φ 0 = s` and `φ r = t`; every `φ tm` with
`tm ∈ [0, r]` lies in `Q`; each variable outside `sys` keeps its initial value along `φ` on
`[0, r]`; and for every equation `x' = e` in `sys` and every `t₀ ∈ [0, r]`, `φ · x` has
derivative `e.eval (φ t₀)` at `t₀` within `[0, r]` (one-sided at `0` and `r`). Only the
restriction of the total path `φ` to `[0, r]` matters. For `r = 0` the derivative condition is
vacuous, so a flow of duration zero exists exactly when `s = t` and `s ∈ Q`. A variable named
twice in `sys` must satisfy both equations (cf. the raw `Cslib.DL.Program.ode` syntax). -/
def IsEvolutionFlow {V : Type u} (sys : List (V × Term V))
    (Q : Set (State V)) (s t : State V) (r : ℝ) (φ : ℝ → State V) : Prop :=
  0 ≤ r ∧
  φ 0 = s ∧
  φ r = t ∧
  (∀ tm ∈ Set.Icc 0 r, φ tm ∈ Q) ∧
  (∀ y, y ∉ sys.unzip.1 → ∀ tm ∈ Set.Icc 0 r, φ tm y = s y) ∧
  ∀ x e, (x, e) ∈ sys → ∀ t₀ ∈ Set.Icc 0 r,
    HasDerivWithinAt (fun tm => φ tm x) (e.eval (φ t₀)) (Set.Icc 0 r) t₀

end Cslib.DL

-- Keep the qualified name used by the original wanted module and the existing article.
namespace MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted

open Cslib.DL

universe u

/-- **Differential dynamic logic semantics.** For variables `V` with decidable equality,
states assign a real number to each variable. This bundles the transition and satisfaction
semantics with the evolution relation that accepts precisely the ODE flows of
`Cslib.DL.IsEvolutionFlow`: a duration `r ≥ 0`, a path from the initial to the final state
that leaves non-evolving variables fixed, and the ODE equations and evolution domain
respected throughout the interval. The ODE program reads its domain formula through the
same satisfaction relation. Derivatives follow `IsEvolutionFlow`, using derivatives
within `[0, r]`, including the one-sided endpoints when `r > 0`.

Assignment updates one variable to the evaluated term, nondeterministic assignment updates
it to any real value, and a test leaves the state unchanged when the formula holds.
Sequencing, choice and iteration are relational composition, union and reflexive-transitive
closure. A box requires the postcondition at every successor; a diamond requires it at some
successor. The grammar, evaluation and discrete clauses are reused from `Cslib.DL`.

Sources: A. Platzer, *Overview of Logical Foundations of Cyber-Physical Systems*,
arXiv:1910.11232 (https://arxiv.org/pdf/1910.11232), Definitions 1, 2 and 4. Its grammar
omits `x := *`; that clause follows the existing `Cslib.DL` extension. A. Platzer,
*Differential Dynamic Logic for Hybrid Systems*, J. Autom. Reason. 41(2) (2008), 143–189
(https://symbolaris.com/pub/freedL.pdf), Definition 5, gives the evolution-domain and
continuous-flow conditions (with continuity at the endpoints and differentiation on the
interior in its formulation). -/
public def differential_dynamic_logic_semantics {V : Type u} [DecidableEq V] :
    { ev : Evolution V //
      (∀ (sys : List (V × Term V)) (Q : Set (State V)) (s t : State V),
        ev sys Q s t ↔
          ∃ r : ℝ, ∃ φ : ℝ → State V, IsEvolutionFlow sys Q s t r φ) ∧
      (∀ (sys : List (V × Term V)) (Q : Formula V) (s t : State V),
        ProgRel ev (.ode sys Q) s t ↔
          ∃ r : ℝ, ∃ φ : ℝ → State V,
            IsEvolutionFlow sys {u | Sat ev Q u} s t r φ) ∧
      (∀ (x : V) (e : Term V) (s t : State V),
        ProgRel ev (.assign x e) s t ↔ t = Function.update s x (e.eval s)) ∧
      (∀ (x : V) (s t : State V),
        ProgRel ev (.assignAny x) s t ↔
          ∃ v : ℝ, t = Function.update s x v) ∧
      (∀ (Q : Formula V) (s t : State V),
        ProgRel ev (.test Q) s t ↔ (t = s ∧ Sat ev Q s)) ∧
      (∀ (α β : Program V) (s t : State V),
        ProgRel ev (.seq α β) s t ↔
          ∃ u, ProgRel ev α s u ∧ ProgRel ev β u t) ∧
      (∀ (α β : Program V) (s t : State V),
        ProgRel ev (.choice α β) s t ↔
          ProgRel ev α s t ∨ ProgRel ev β s t) ∧
      (∀ (α : Program V) (s t : State V),
        ProgRel ev (.loop α) s t ↔
          Relation.ReflTransGen (ProgRel ev α) s t) ∧
      (∀ (α : Program V) (P : Formula V) (s : State V),
        Sat ev (.box α P) s ↔ ∀ t, ProgRel ev α s t → Sat ev P t) ∧
      (∀ (α : Program V) (P : Formula V) (s : State V),
        Sat ev (.dia α P) s ↔ ∃ t, ProgRel ev α s t ∧ Sat ev P t) } := by
  refine ⟨fun sys Q s t ↦ ∃ r, ∃ φ, IsEvolutionFlow sys Q s t r φ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first | rfl | simp only [ProgRel, Sat]

end MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted
