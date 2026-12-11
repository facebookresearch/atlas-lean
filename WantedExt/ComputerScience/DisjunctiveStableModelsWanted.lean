/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LogicProgramming.NormalAnswerSets
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import Mathlib.Data.Set.Countable

public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

/-- A disjunctive rule has a nonempty finite head and finite positive and negative bodies. -/
structure DisjunctiveRule (α : Type*) where
  head : Finset α
  pos : Finset α
  neg : Finset α
  head_nonempty : head.Nonempty

open Classical in
/-- All atoms occurring in a disjunctive rule. -/
noncomputable def DisjunctiveRule.atoms {α : Type*} (r : DisjunctiveRule α) : Finset α :=
  r.head ∪ r.pos ∪ r.neg

/-- The normal rule with no head whose positive body is the set of all atoms of the rule and
whose negative body is empty; the normal-rule API reads the rule's variables and function symbols
from it. -/
noncomputable def DisjunctiveRule.carrier {α : Type*} (r : DisjunctiveRule α) : NormalRule α :=
  ⟨none, r.atoms, ∅⟩

/-- The variables actually occurring in the rule, without a safety requirement. -/
noncomputable def DisjunctiveRule.variables {L : Language}
    (r : DisjunctiveRule (RuleAtom L ℕ)) : Set ℕ := r.carrier.variables

open Classical in
/-- Simultaneous substitution on an atom whose variables occur in the rule. -/
noncomputable def DisjunctiveRule.groundAtom {L : Language}
    (r : DisjunctiveRule (RuleAtom L ℕ)) (σ : r.variables → L.Term Empty)
    (a : {a // a ∈ r.atoms}) : RuleAtom L Empty :=
  letI : DecidableEq ℕ := Classical.decEq ℕ
  ⟨a.val.arity, a.val.rel, fun i ↦
    ((a.val.args i).restrictVar (Set.inclusion (fun _ hx ↦
      (NormalRule.mem_variables_iff (r := r.carrier)).mpr
        ⟨a.val, Or.inr (Or.inl a.property), i, hx⟩))).subst σ⟩

open Classical in
/-- Grounding substitutes only occurring variables and preserves both body signs. -/
noncomputable def DisjunctiveRule.groundInstance {L : Language}
    (r : DisjunctiveRule (RuleAtom L ℕ)) (σ : r.variables → L.Term Empty) :
    DisjunctiveRule (RuleAtom L Empty) :=
  { head := r.head.attach.image (fun a ↦ r.groundAtom σ
      ⟨a.val, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl a.property)))⟩)
    pos := r.pos.attach.image (fun a ↦ r.groundAtom σ
      ⟨a.val, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr a.property)))⟩)
    neg := r.neg.attach.image (fun a ↦ r.groundAtom σ
      ⟨a.val, Finset.mem_union.mpr (Or.inr a.property)⟩)
    head_nonempty := by
      obtain ⟨a, ha⟩ := r.head_nonempty
      exact ⟨_, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩⟩ }

/-- A disjunctive program is a finite set of first-order rules; variables are natural numbers. -/
abbrev DisjunctiveProgram (L : Language) := Finset (DisjunctiveRule (RuleAtom L ℕ))

open Classical in
/-- A safe normal program carrying exactly the function symbols of the disjunctive program. -/
noncomputable def DisjunctiveProgram.vocabulary {L : Language} (P : DisjunctiveProgram L) :
    SafeNormalProgram L ℕ :=
  { rules := P.image DisjunctiveRule.carrier
    safe := by
      intro s hs
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
      rw [NormalRule.isSafe_iff]
      simp [DisjunctiveRule.carrier] }

/-- Ground terms built only from the constants and function symbols occurring in the program. -/
noncomputable def DisjunctiveProgram.herbrandUniverse {L : Language}
    (P : DisjunctiveProgram L) : Set (L.Term Empty) := P.vocabulary.herbrandUniverse

/-- All ground instances under assignments into the program's Herbrand universe.
A variable-free rule keeps its instance even if the universe is empty. -/
noncomputable def DisjunctiveProgram.ground {L : Language} (P : DisjunctiveProgram L) :
    Set (DisjunctiveRule (RuleAtom L Empty)) :=
  {s | ∃ r ∈ P, ∃ σ : r.variables → P.herbrandUniverse,
    r.groundInstance (Subtype.val ∘ σ) = s}

/-- Normality requires exactly one head atom in each rule. -/
def DisjunctiveProgram.IsNormal {L : Language} (P : DisjunctiveProgram L) : Prop :=
  ∀ r ∈ P, r.head.card = 1

/-- A Herbrand interpretation can be an arbitrary set of program-local ground atoms. -/
noncomputable def DisjunctiveProgram.IsInterpretation {L : Language}
    (P : DisjunctiveProgram L) (M : Set (RuleAtom L Empty)) : Prop :=
  ∀ a ∈ M, ∀ i, a.args i ∈ P.herbrandUniverse

/-- A model of positive rules contains a head atom whenever it contains the positive body. -/
def DisjunctivePositiveModel {α : Type*} (G : Set (DisjunctiveRule α)) (M : Set α) : Prop :=
  ∀ r ∈ G, (∀ a ∈ r.pos, a ∈ M) → ∃ a ∈ r.head, a ∈ M

/-- The reduct discards rules whose negative bodies meet the interpretation and erases negation. -/
def disjunctiveReduct {α : Type*} (G : Set (DisjunctiveRule α)) (M : Set α) :
    Set (DisjunctiveRule α) :=
  {s | ∃ r ∈ G, (∀ a ∈ r.neg, a ∉ M) ∧ s = {r with neg := ∅}}

open Classical in
/-- The existing ground normal syntax for singleton-headed disjunctive rules. -/
noncomputable def disjunctiveNormalGround {α : Type*} (G : Set (DisjunctiveRule α)) :
    Set (NormalRule α) :=
  {s | ∃ r ∈ G, ∃ a, r.head = {a} ∧ s = ⟨some a, r.pos, r.neg⟩}

open Classical in
/-- The existing definite-clause syntax for the positive singleton-headed reduct. -/
noncomputable def disjunctiveDefiniteReduct {α : Type*}
    (G : Set (DisjunctiveRule α)) (M : Set α) : Set (DefiniteClause α) :=
  {c | ∃ r ∈ disjunctiveReduct G M, r.head = {c.head} ∧ c.body = r.pos.toList}

/-- The first-order language restricts functions to the program's vocabulary.
Predicates from the ambient language can also occur in queried sentences. -/
noncomputable def DisjunctiveProgram.herbrandLanguage {L : Language}
    (P : DisjunctiveProgram L) : Language where
  Functions n := {f : L.Functions n // P.vocabulary.UsesFunction f}
  Relations n := L.Relations n

/-- The Herbrand structure uses term construction for functions and membership for predicates. -/
@[instance_reducible]
noncomputable def DisjunctiveProgram.herbrandStructure {L : Language}
    (P : DisjunctiveProgram L) (M : Set (RuleAtom L Empty)) :
    P.herbrandLanguage.Structure P.herbrandUniverse where
  funMap f ts := ⟨Term.func f.val (Subtype.val ∘ ts),
    SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr
      ⟨f.property, fun i ↦ (ts i).property⟩⟩
  RelMap R ts := (⟨_, R, Subtype.val ∘ ts⟩ : RuleAtom L Empty) ∈ M

/-- Satisfaction of a closed first-order formula in the interpretation's Herbrand structure. -/
noncomputable def DisjunctiveProgram.Realizes {L : Language}
    (P : DisjunctiveProgram L) (M : Set (RuleAtom L Empty))
    (φ : P.herbrandLanguage.Sentence) : Prop :=
  letI := P.herbrandStructure M
  Sentence.Realize P.herbrandUniverse φ

/-- **Stable-model semantics of a disjunctive program.** For a disjunctive program `P`: a
predicate `stable` on sets of ground atoms that holds exactly for the Herbrand interpretations `M`
that are subset-minimal models of the reduct of `Ground(P)` at `M`; a proof that `Ground(P)` is
countable; propositions `consistent` (some stable model exists) and `inconsistent` (none exists);
predicates `skeptical` and `credulous` on closed sentences of the Herbrand language of `P`, true
when every, respectively some, stable model satisfies the sentence; and, for normal `P` and every
`M`, proofs that the least model of the definite-clause form of the reduct is the least model of
the reduct, that `M` is stable exactly when it equals that least model, and exactly when it is an
answer set of the normal-rule form of `Ground(P)`. -/
structure DisjunctiveStableModelSemantics {L : Language} (P : DisjunctiveProgram L) where
  stable : Set (RuleAtom L Empty) → Prop
  stable_iff : ∀ M, stable M ↔ P.IsInterpretation M ∧
    Minimal (DisjunctivePositiveModel (disjunctiveReduct P.ground M)) M
  ground_countable : P.ground.Countable
  consistent : Prop
  consistent_iff : consistent ↔ ∃ M, stable M
  inconsistent : Prop
  inconsistent_iff : inconsistent ↔ ¬ consistent
  skeptical : P.herbrandLanguage.Sentence → Prop
  skeptical_iff : ∀ φ, skeptical φ ↔ ∀ M, stable M → P.Realizes M φ
  credulous : P.herbrandLanguage.Sentence → Prop
  credulous_iff : ∀ φ, credulous φ ↔ ∃ M, stable M ∧ P.Realizes M φ
  normal_least : P.IsNormal → ∀ M,
    IsLeast {J | DisjunctivePositiveModel (disjunctiveReduct P.ground M) J}
      (leastModel (disjunctiveDefiniteReduct P.ground M))
  normal_stable_iff : P.IsNormal → ∀ M,
    stable M ↔ M = leastModel (disjunctiveDefiniteReduct P.ground M)
  normal_answerSet_iff : P.IsNormal → ∀ M,
    stable M ↔ GroundIsAnswerSet (disjunctiveNormalGround P.ground) M

/-- **Stable models of disjunctive programs with function symbols.** For every finite program
with finite nonempty rule heads, provide stable-model semantics: ground over the program's
constants and function symbols, form the Gelfond–Lifschitz reduct, and take its subset-minimal
Herbrand models. Grounding is countable, but neither groundings nor interpretations are required
to be finite. Consistency is existence of a stable model; skeptical and credulous consequences
use genuine closed first-order sentence satisfaction in all or some stable models respectively.
For normal programs the reduct has a least model, stability is equality with it, and these models
are the existing normal-program answer sets. There is no safety, existence or uniqueness
assumption on stable models. Function and relation symbols may come from any arity-indexed
language; only occurring function symbols generate ground terms. No fresh constant is added
when the program contains none, so empty universes use Mathlib's empty-structure semantics.

Source: Sabrina Baselice, Piero A. Bonatti and Giovanni Criscuolo, "On finitely recursive
programs", Theory and Practice of Logic Programming 9(2), pp. 213–238 (2009), §2 of
arXiv:0901.2850v1, <https://arxiv.org/abs/0901.2850v1>;
<https://doi.org/10.1017/S147106840900372X>. -/
def_wanted disjunctiveStableModelSemantics {L : Language} (P : DisjunctiveProgram L) :
  DisjunctiveStableModelSemantics P

end Cslib.LogicProgramming
