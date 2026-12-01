/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Untyped.LazyConvergence
public import Mathlib.Order.FixedPoints

/-!
# Applicative similarity and bisimilarity for the lazy λ-calculus

Applicative similarity `≲` and applicative bisimilarity `≃` on closed locally nameless λ-terms,
as greatest fixed points of monotone operators on relations, following Pitts' call-by-name
applicative similarity and bisimilarity and Abramsky's applicative bisimulation.

A relation `R` is an applicative simulation (`IsAppSimulation`) when every related pair `M R N`
consists of closed terms such that, whenever `M` evaluates to an abstraction `λ. M'`, the term
`N` evaluates to an abstraction `λ. N'` with `M' ^ P R N' ^ P` for every closed term `P`. This is
the condition `SimCond R M N`, the monotone operator `simOp` sends `R` to it, and applicative
similarity (`AppSimilar`) is the greatest fixed point of `simOp`. A relation is an applicative
bisimulation (`IsAppBisimulation`) when it and its converse are applicative simulations
(`BisimCond`, `bisimOp`), and applicative bisimilarity (`AppBisimilar`) is the greatest fixed
point of `bisimOp`. Because evaluation is deterministic, bisimilarity is mutual similarity
(`appBisimilar_iff_appSimilar`).

All relations here relate closed terms only: closedness is part of the simulation condition, and
the instantiating arguments `P` range over closed terms.

## Main definitions

- `SimCond`, `simOp` and `IsAppSimulation` : the applicative simulation condition, its monotone
  operator, and applicative simulations.
- `AppSimilar` : applicative similarity, written `M ≲ N`.
- `BisimCond`, `bisimOp` and `IsAppBisimulation` : the applicative bisimulation condition, its
  monotone operator, and applicative bisimulations.
- `AppBisimilar` : applicative bisimilarity, written `M ≃ N`.

## Main results

- `appSimilar_iff`, `IsAppSimulation.le_appSimilar` and `isAppSimulation_appSimilar` :
  similarity is a fixed point of `simOp`, contains every applicative simulation, and is one.
- `appSimilar_refl`, `appSimilar_trans` and `appSimilar_closed` : when names have decidable
  equality and a fresh name outside every finite set, similarity is a preorder on closed terms;
  it relates only closed terms.
- `appBisimilar_iff`, `IsAppBisimulation.le_appBisimilar`, `appBisimilar_refl`,
  `appBisimilar_symm` and `appBisimilar_trans` : the same for bisimilarity, which under those
  name assumptions is an equivalence on closed terms.
- `appBisimilar_iff_appSimilar` : bisimilarity is mutual similarity.
- `appSimilar_of_not_converges` : a closed divergent term is below every closed term.
- `appSimilar_of_eval_imp` : under the same name assumptions, a closed term is below every
  closed term that has all of its values.

## References

- A. M. Pitts, *Howe's method for higher-order languages*, in D. Sangiorgi and J. Rutten (eds.),
  *Advanced Topics in Bisimulation and Coinduction*, Cambridge University Press, 2011,
  Section 5.9 (call-by-name applicative similarity and bisimilarity) and Section 5.3 (the
  greatest fixed point formulation and its basic properties).
- S. Abramsky, *The lazy lambda calculus*, in D. A. Turner (ed.), *Research Topics in Functional
  Programming*, Addison-Wesley, 1990, Definition 2.3 and Proposition 2.7.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarity

open Term LazyConvergence
open scoped Term LazyConvergence

universe u

variable {Var : Type u}

/-- **The applicative simulation condition.** When names have decidable equality, `SimCond R M N`
holds when `M` and `N` are closed and, whenever `M` evaluates to an abstraction `λ. M'`, the term
`N` evaluates to an abstraction `λ. N'` such that `M' ^ P` and `N' ^ P` are related by `R` for
every closed term `P`. -/
def SimCond [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) : Prop :=
  Closed M ∧ Closed N ∧
    ∀ M', M ⇓ Term.abs M' → ∃ N', N ⇓ Term.abs N' ∧ ∀ P, Closed P → R (M' ^ P) (N' ^ P)

/-- **The simulation condition is monotone.** When names have decidable equality, if `R ≤ S`,
then `SimCond R ≤ SimCond S`. -/
theorem simCond_mono [DecidableEq Var] : Monotone (SimCond (Var := Var)) := by
  intro R S hRS M N ⟨hM, hN, h⟩
  refine ⟨hM, hN, fun M' hM' => ?_⟩
  obtain ⟨N', hN', hP⟩ := h M' hM'
  exact ⟨N', hN', fun P hP' => hRS _ _ (hP P hP')⟩

/-- **The applicative simulation operator.** When names have decidable equality, the monotone
operator on relations between terms that sends `R` to `SimCond R`. -/
def simOp [DecidableEq Var] : (Term Var → Term Var → Prop) →o (Term Var → Term Var → Prop) :=
  ⟨SimCond, simCond_mono⟩

/-- **Applicative simulations.** When names have decidable equality, a relation `R` between terms
is an applicative simulation when `R ≤ simOp R`. -/
def IsAppSimulation [DecidableEq Var] (R : Term Var → Term Var → Prop) : Prop := R ≤ simOp R

/-- **Applicative similarity.** When names have decidable equality, applicative similarity is the
greatest fixed point of `simOp`. -/
def AppSimilar [DecidableEq Var] : Term Var → Term Var → Prop := simOp.gfp

@[inherit_doc]
scoped infix:50 " ≲ " => AppSimilar

/-- **The applicative bisimulation condition.** When names have decidable equality,
`BisimCond R M N` holds when `simOp R M N` and `simOp (flip R) N M` hold: the pair is matched by
`R` from `M` to `N`, and by the converse of `R` from `N` to `M`. -/
def BisimCond [DecidableEq Var] (R : Term Var → Term Var → Prop) (M N : Term Var) : Prop :=
  simOp R M N ∧ simOp (flip R) N M

/-- **The bisimulation condition is monotone.** When names have decidable equality, if `R ≤ S`,
then `BisimCond R ≤ BisimCond S`. -/
theorem bisimCond_mono [DecidableEq Var] : Monotone (BisimCond (Var := Var)) := by
  intro R S hRS M N ⟨h₁, h₂⟩
  exact ⟨simOp.mono hRS M N h₁, simOp.mono (fun A B h => hRS B A h) N M h₂⟩

/-- **The applicative bisimulation operator.** When names have decidable equality, the monotone
operator on relations between terms that sends `R` to `BisimCond R`. -/
def bisimOp [DecidableEq Var] : (Term Var → Term Var → Prop) →o (Term Var → Term Var → Prop) :=
  ⟨BisimCond, bisimCond_mono⟩

/-- **Applicative bisimulations.** When names have decidable equality, a relation `R` between
terms is an applicative bisimulation when `R ≤ bisimOp R`. -/
def IsAppBisimulation [DecidableEq Var] (R : Term Var → Term Var → Prop) : Prop :=
  R ≤ bisimOp R

/-- **Applicative bisimilarity.** When names have decidable equality, applicative bisimilarity is
the greatest fixed point of `bisimOp`. -/
def AppBisimilar [DecidableEq Var] : Term Var → Term Var → Prop := bisimOp.gfp

@[inherit_doc]
scoped infix:50 " ≃ " => AppBisimilar

/-- **Similarity is a fixed point.** When names have decidable equality, `M ≲ N` if and only if
`simOp AppSimilar M N`. -/
theorem appSimilar_iff [DecidableEq Var] {M N : Term Var} : M ≲ N ↔ simOp AppSimilar M N :=
  Iff.of_eq (congrFun (congrFun simOp.map_gfp.symm M) N)

/-- **Coinduction for similarity.** When names have decidable equality, every applicative
simulation `R` is contained in applicative similarity. -/
theorem IsAppSimulation.le_appSimilar [DecidableEq Var] {R : Term Var → Term Var → Prop}
    (h : IsAppSimulation R) : R ≤ AppSimilar := simOp.le_gfp h

/-- **Similarity is a simulation.** When names have decidable equality, applicative similarity is
an applicative simulation. -/
theorem isAppSimulation_appSimilar [DecidableEq Var] :
    IsAppSimulation (AppSimilar (Var := Var)) := simOp.map_gfp.ge

/-- **Similarity is reflexive on closed terms.** When a fresh name can be chosen outside every
finite set of names (`HasFresh Var`) and names have decidable equality, every closed term `M`
satisfies `M ≲ M`. -/
theorem appSimilar_refl [HasFresh Var] [DecidableEq Var] {M : Term Var} (hM : Closed M) :
    M ≲ M := by
  refine IsAppSimulation.le_appSimilar (R := fun A B => A = B ∧ Closed A) ?_ M M ⟨rfl, hM⟩
  rintro A B ⟨rfl, hA⟩
  exact ⟨hA, hA, fun A' h => ⟨A', h, fun P hP => ⟨rfl, closed_open (h.closed hA) hP⟩⟩⟩

/-- **Similarity is transitive.** When names have decidable equality, if `M ≲ N` and `N ≲ P`,
then `M ≲ P`. -/
theorem appSimilar_trans [DecidableEq Var] {M N P : Term Var} (h₁ : M ≲ N) (h₂ : N ≲ P) :
    M ≲ P := by
  refine IsAppSimulation.le_appSimilar (R := fun A C => ∃ B, AppSimilar A B ∧ AppSimilar B C) ?_
    M P ⟨N, h₁, h₂⟩
  rintro A C ⟨B, hAB, hBC⟩
  obtain ⟨hA, -, fAB⟩ := appSimilar_iff.mp hAB
  obtain ⟨-, hC, fBC⟩ := appSimilar_iff.mp hBC
  refine ⟨hA, hC, fun A' hA' => ?_⟩
  obtain ⟨B', hB', gAB⟩ := fAB A' hA'
  obtain ⟨C', hC', gBC⟩ := fBC B' hB'
  exact ⟨C', hC', fun Q hQ => ⟨B' ^ Q, gAB Q hQ, gBC Q hQ⟩⟩

/-- **Similarity relates closed terms.** When names have decidable equality, if `M ≲ N`, then `M`
and `N` are closed. -/
theorem appSimilar_closed [DecidableEq Var] {M N : Term Var} (h : M ≲ N) :
    Closed M ∧ Closed N := by
  obtain ⟨hM, hN, -⟩ := appSimilar_iff.mp h
  exact ⟨hM, hN⟩

/-- **Bisimilarity is a fixed point.** When names have decidable equality, `M ≃ N` if and only if
`bisimOp AppBisimilar M N`. -/
theorem appBisimilar_iff [DecidableEq Var] {M N : Term Var} :
    M ≃ N ↔ bisimOp AppBisimilar M N := Iff.of_eq (congrFun (congrFun bisimOp.map_gfp.symm M) N)

/-- **Coinduction for bisimilarity.** When names have decidable equality, every applicative
bisimulation `R` is contained in applicative bisimilarity. -/
theorem IsAppBisimulation.le_appBisimilar [DecidableEq Var] {R : Term Var → Term Var → Prop}
    (h : IsAppBisimulation R) : R ≤ AppBisimilar := bisimOp.le_gfp h

/-- **Bisimilarity is reflexive on closed terms.** When a fresh name can be chosen outside every
finite set of names (`HasFresh Var`) and names have decidable equality, every closed term `M`
satisfies `M ≃ M`. -/
theorem appBisimilar_refl [HasFresh Var] [DecidableEq Var] {M : Term Var} (hM : Closed M) :
    M ≃ M := by
  refine IsAppBisimulation.le_appBisimilar (R := fun A B => A = B ∧ Closed A) ?_ M M ⟨rfl, hM⟩
  rintro A B ⟨rfl, hA⟩
  exact ⟨⟨hA, hA, fun A' h => ⟨A', h, fun P hP => ⟨rfl, closed_open (h.closed hA) hP⟩⟩⟩,
    ⟨hA, hA, fun A' h => ⟨A', h, fun P hP => ⟨rfl, closed_open (h.closed hA) hP⟩⟩⟩⟩

/-- **Bisimilarity is symmetric.** When names have decidable equality, if `M ≃ N`, then
`N ≃ M`. -/
theorem appBisimilar_symm [DecidableEq Var] {M N : Term Var} (h : M ≃ N) : N ≃ M := by
  refine IsAppBisimulation.le_appBisimilar (R := flip AppBisimilar) ?_ N M h
  intro A B hBA
  obtain ⟨h₁, h₂⟩ := appBisimilar_iff.mp (show AppBisimilar B A from hBA)
  exact ⟨h₂, h₁⟩

/-- **Bisimilarity is transitive.** When names have decidable equality, if `M ≃ N` and `N ≃ P`,
then `M ≃ P`. -/
theorem appBisimilar_trans [DecidableEq Var] {M N P : Term Var} (h₁ : M ≃ N) (h₂ : N ≃ P) :
    M ≃ P := by
  refine IsAppBisimulation.le_appBisimilar
    (R := fun A C => ∃ B, AppBisimilar A B ∧ AppBisimilar B C) ?_ M P ⟨N, h₁, h₂⟩
  rintro A C ⟨B, hAB, hBC⟩
  obtain ⟨⟨hA, -, fAB⟩, ⟨-, -, gAB⟩⟩ := appBisimilar_iff.mp hAB
  obtain ⟨⟨-, hC, fBC⟩, ⟨-, -, gBC⟩⟩ := appBisimilar_iff.mp hBC
  refine ⟨⟨hA, hC, fun A' hA' => ?_⟩, ⟨hC, hA, fun C' hC' => ?_⟩⟩
  · obtain ⟨B', hB', kAB⟩ := fAB A' hA'
    obtain ⟨C', hC', kBC⟩ := fBC B' hB'
    exact ⟨C', hC', fun Q hQ => ⟨B' ^ Q, kAB Q hQ, kBC Q hQ⟩⟩
  · obtain ⟨B', hB', kCB⟩ := gBC C' hC'
    obtain ⟨A', hA', kBA⟩ := gAB B' hB'
    exact ⟨A', hA', fun Q hQ => ⟨B' ^ Q, kBA Q hQ, kCB Q hQ⟩⟩

/-- **Bisimilarity is mutual similarity.** When names have decidable equality, `M ≃ N` if and
only if `M ≲ N` and `N ≲ M`. -/
theorem appBisimilar_iff_appSimilar [DecidableEq Var] {M N : Term Var} :
    M ≃ N ↔ M ≲ N ∧ N ≲ M := by
  constructor
  · intro h
    have hsim : IsAppSimulation (AppBisimilar (Var := Var)) := fun A B hAB =>
      (appBisimilar_iff.mp hAB).1
    have hsim' : IsAppSimulation (flip (AppBisimilar (Var := Var))) := fun A B hBA =>
      (appBisimilar_iff.mp (show AppBisimilar B A from hBA)).2
    exact ⟨hsim.le_appSimilar M N h, hsim'.le_appSimilar N M h⟩
  · rintro ⟨h₁, h₂⟩
    refine IsAppBisimulation.le_appBisimilar
      (R := fun A B => AppSimilar A B ∧ AppSimilar B A) ?_ M N ⟨h₁, h₂⟩
    rintro A B ⟨hAB, hBA⟩
    obtain ⟨hA, hB, fAB⟩ := appSimilar_iff.mp hAB
    obtain ⟨-, -, fBA⟩ := appSimilar_iff.mp hBA
    refine ⟨⟨hA, hB, fun A' hA' => ?_⟩, ⟨hB, hA, fun B' hB' => ?_⟩⟩
    · obtain ⟨B', hB', kAB⟩ := fAB A' hA'
      obtain ⟨A'', hA'', kBA⟩ := fBA B' hB'
      cases Eval.deterministic hA' hA''
      exact ⟨B', hB', fun Q hQ => ⟨kAB Q hQ, kBA Q hQ⟩⟩
    · obtain ⟨A', hA', kBA⟩ := fBA B' hB'
      obtain ⟨B'', hB'', kAB⟩ := fAB A' hA'
      cases Eval.deterministic hB' hB''
      exact ⟨A', hA', fun Q hQ => ⟨kAB Q hQ, kBA Q hQ⟩⟩

/-- **Divergent terms are least.** When names have decidable equality, if `M` and `N` are closed
and `M` does not converge, then `M ≲ N`. -/
theorem appSimilar_of_not_converges [DecidableEq Var] {M N : Term Var} (hM : Closed M)
    (hN : Closed N) (h : ¬ Converges M) : M ≲ N := by
  refine IsAppSimulation.le_appSimilar (R := fun A B => A = M ∧ B = N) ?_ M N ⟨rfl, rfl⟩
  rintro A B ⟨rfl, rfl⟩
  exact ⟨hM, hN, fun M' hM' => absurd ⟨_, hM'⟩ h⟩

/-- **Terms with the same values are similar.** When a fresh name can be chosen outside every
finite set of names (`HasFresh Var`) and names have decidable equality, if `M` and `N` are closed
and every value of `M` is a value of `N`, then `M ≲ N`. -/
theorem appSimilar_of_eval_imp [HasFresh Var] [DecidableEq Var] {M N : Term Var}
    (hM : Closed M) (hN : Closed N) (h : ∀ V, M ⇓ V → N ⇓ V) : M ≲ N := by
  refine IsAppSimulation.le_appSimilar
    (R := fun A B => (A = M ∧ B = N) ∨ (A = B ∧ Closed A)) ?_ M N (Or.inl ⟨rfl, rfl⟩)
  rintro A B (⟨rfl, rfl⟩ | ⟨rfl, hA⟩)
  · exact ⟨hM, hN, fun M' hM' =>
      ⟨M', h _ hM', fun P hP => Or.inr ⟨rfl, closed_open (hM'.closed hM) hP⟩⟩⟩
  · exact ⟨hA, hA, fun A' hA' =>
      ⟨A', hA', fun P hP => Or.inr ⟨rfl, closed_open (hA'.closed hA) hP⟩⟩⟩

end Cslib.LambdaCalculus.LocallyNameless.Untyped.ApplicativeSimilarity
