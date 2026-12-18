/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.NormalAnswerSets
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-!
# Stable models of disjunctive programs with function symbols

A finite disjunctive logic program consists of rules with nonempty finite heads and finite
positive and negative bodies over an arbitrary arity-indexed first-order language. Grounding
substitutes ground terms built from the constants and function symbols occurring in the program
for the variables occurring in each rule, producing a countable (possibly infinite) set of ground
rules. A stable model is a Herbrand interpretation that is a subset-minimal model of the
Gelfond–Lifschitz reduct of the grounding at that interpretation.

## Main definitions

- `Cslib.LogicProgramming.DisjunctiveRule` and `Cslib.LogicProgramming.DisjunctiveProgram`:
  disjunctive rules with nonempty finite heads and finite programs over an arbitrary first-order
  language.
- `Cslib.LogicProgramming.DisjunctiveProgram.ground`, `Cslib.LogicProgramming.disjunctiveReduct`,
  and `Cslib.LogicProgramming.DisjunctivePositiveModel`: grounding over the program's Herbrand
  universe, Gelfond–Lifschitz reduct, and satisfaction of positive disjunctive ground rules.
- `Cslib.LogicProgramming.DisjunctiveStableModelSemantics` and
  `Cslib.LogicProgramming.disjunctiveStableModelSemantics`: stable models, countability of the
  grounding, consistency, skeptical and credulous first-order consequences, and the equivalence
  with least definite-reduct models and normal-program answer sets for normal programs.

## References

- Sabrina Baselice, Piero A. Bonatti and Giovanni Criscuolo, *On finitely recursive programs*,
  Theory and Practice of Logic Programming 9(2), pp. 213–238, 2009,
  <https://doi.org/10.1017/S147106840900372X>; §2 ("Preliminaries") of arXiv:0901.2850v1,
  the version read, <https://arxiv.org/abs/0901.2850v1>.
-/

@[expose] public section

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

end Cslib.LogicProgramming

end

public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

private theorem termSymbols_finite {L : Language} {α : Type*} {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) : (Cslib.Logic.FOL.termSymbols t).Finite := by
  induction t with
  | var _ =>
    simp [Cslib.Logic.FOL.termSymbols]
  | func f ts ih =>
    simp only [Cslib.Logic.FOL.termSymbols]
    exact (Set.finite_singleton _).union (Set.finite_iUnion ih)

private theorem usedFunctions_finite {L : Language} (P : DisjunctiveProgram L) :
    {p : Σ n, L.Functions n | P.vocabulary.UsesFunction p.2}.Finite := by
  classical
  let S : Set L.Symbols :=
    ⋃ r ∈ (↑P : Set (DisjunctiveRule (RuleAtom L ℕ))),
      ⋃ a ∈ (↑r.atoms : Set (RuleAtom L ℕ)), ⋃ i : Fin a.arity,
        Cslib.Logic.FOL.termSymbols ((a.args i).relabel (Sum.inl (β := Fin 0)))
  have hS : S.Finite := by
    refine P.finite_toSet.biUnion fun r _ ↦ r.atoms.finite_toSet.biUnion fun a _ ↦ ?_
    exact Set.finite_iUnion fun i ↦ termSymbols_finite _
  have hsub : {p : Σ n, L.Functions n | P.vocabulary.UsesFunction p.2} ⊆ Sum.inl ⁻¹' S := by
    rintro ⟨n, f⟩ hf
    obtain ⟨s, hs, a, ha, i, hi⟩ := SafeNormalProgram.usesFunction_iff.mp hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have ha' : a ∈ r.atoms := by
      simpa [DisjunctiveRule.carrier] using ha
    exact Set.mem_biUnion hr (Set.mem_biUnion ha' (Set.mem_iUnion.mpr ⟨i, hi⟩))
  exact (hS.preimage Sum.inl_injective.injOn).subset hsub

private noncomputable def depthUniverse {L : Language} (P : DisjunctiveProgram L) :
    ℕ → Set (L.Term Empty)
  | 0 => ∅
  | d + 1 => depthUniverse P d ∪
      ⋃ p : {p : Σ n, L.Functions n // P.vocabulary.UsesFunction p.2},
        Set.range (fun ts : Fin p.1.1 → depthUniverse P d ↦ Term.func p.1.2 (Subtype.val ∘ ts))

private theorem depthUniverse_mono {L : Language} (P : DisjunctiveProgram L) :
    Monotone (depthUniverse P) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private theorem depthUniverse_countable {L : Language} (P : DisjunctiveProgram L) (d : ℕ) :
    (depthUniverse P d).Countable := by
  have : Countable {p : Σ n, L.Functions n // P.vocabulary.UsesFunction p.2} :=
    (usedFunctions_finite P).countable.to_subtype
  induction d with
  | zero => exact Set.countable_empty
  | succ d ih =>
    have : Countable (depthUniverse P d) := ih.to_subtype
    refine ih.union (Set.countable_iUnion fun p ↦ ?_)
    exact Set.countable_range _

private theorem herbrandUniverse_subset_iUnion_depthUniverse {L : Language}
    (P : DisjunctiveProgram L) :
    P.herbrandUniverse ⊆ ⋃ d, depthUniverse P d := by
  intro t ht
  induction t with
  | var x => exact x.elim
  | func f ts ih =>
    obtain ⟨hf, hts⟩ := SafeNormalProgram.func_mem_herbrandUniverse_iff.mp ht
    have hex : ∀ i, ∃ d, ts i ∈ depthUniverse P d := fun i ↦ Set.mem_iUnion.mp (ih i (hts i))
    let d : ℕ := Finset.univ.sup fun i ↦ Classical.choose (hex i)
    refine Set.mem_iUnion.mpr ⟨d + 1, Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨_, f⟩, hf⟩, ?_⟩)⟩
    refine ⟨fun i ↦ ⟨ts i, depthUniverse_mono P (Finset.le_sup (Finset.mem_univ i))
      (Classical.choose_spec (hex i))⟩, ?_⟩
    rfl

private theorem herbrandUniverse_countable {L : Language} (P : DisjunctiveProgram L) :
    P.herbrandUniverse.Countable :=
  (Set.countable_iUnion (depthUniverse_countable P)).mono
    (herbrandUniverse_subset_iUnion_depthUniverse P)

private theorem variables_finite {L : Language} (r : DisjunctiveRule (RuleAtom L ℕ)) :
    r.variables.Finite := by
  have hsub : r.variables ⊆
      ⋃ a ∈ (↑r.atoms : Set (RuleAtom L ℕ)),
        ⋃ i : Fin a.arity, ((a.args i).varFinset : Set ℕ) := by
    intro x hx
    obtain ⟨a, ha, i, hi⟩ := (NormalRule.mem_variables_iff (r := r.carrier)).mp hx
    have ha' : a ∈ r.atoms := by simpa [DisjunctiveRule.carrier] using ha
    have hi' : x ∈ (a.args i).varFinset := by convert hi
    exact Set.mem_biUnion ha' (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hi'⟩)
  exact (r.atoms.finite_toSet.biUnion fun a _ ↦
    Set.finite_iUnion fun i ↦ (a.args i).varFinset.finite_toSet).subset hsub

private theorem ground_countable_proof {L : Language} (P : DisjunctiveProgram L) :
    P.ground.Countable := by
  have : Countable P.herbrandUniverse := (herbrandUniverse_countable P).to_subtype
  have hsub : P.ground ⊆ ⋃ r ∈ (↑P : Set (DisjunctiveRule (RuleAtom L ℕ))),
      Set.range (fun σ : r.variables → P.herbrandUniverse ↦
        r.groundInstance (Subtype.val ∘ σ)) := by
    rintro s ⟨r, hr, σ, rfl⟩
    exact Set.mem_biUnion hr ⟨σ, rfl⟩
  refine (P.countable_toSet.biUnion fun r _ ↦ ?_).mono hsub
  have : Finite r.variables := (variables_finite r).to_subtype
  exact Set.countable_range _

private theorem termSymbols_restrictVar {L : Language} {V W : Type*} [DecidableEq V]
    (t : L.Term V) (f : t.varFinset → W) :
    Cslib.Logic.FOL.termSymbols ((t.restrictVar f).relabel (Sum.inl (β := Fin 0))) =
      Cslib.Logic.FOL.termSymbols (t.relabel (Sum.inl (β := Fin 0))) := by
  induction t with
  | var _ =>
    simp [Term.restrictVar, Term.relabel, Cslib.Logic.FOL.termSymbols]
  | func g ts ih =>
    simp only [Term.restrictVar, Term.relabel, Cslib.Logic.FOL.termSymbols]
    congr 1
    ext s
    simp only [Set.mem_iUnion]
    exact exists_congr fun i ↦ by rw [ih i]

private theorem subst_mem_herbrandUniverse {L : Language} (P : DisjunctiveProgram L)
    {V : Type*} (t : L.Term V) (σ : V → L.Term Empty)
    (ht : ∀ ⦃n : ℕ⦄ (f : L.Functions n),
      Sum.inl ⟨n, f⟩ ∈ Cslib.Logic.FOL.termSymbols (t.relabel (Sum.inl (β := Fin 0))) →
        P.vocabulary.UsesFunction f)
    (hσ : ∀ x, σ x ∈ P.herbrandUniverse) :
    t.subst σ ∈ P.herbrandUniverse := by
  induction t with
  | var x => exact hσ x
  | func f ts ih =>
    apply SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr
    refine ⟨ht f ?_, fun i ↦ ih i (fun n g hg ↦ ht g ?_)⟩
    · simp [Term.relabel, Cslib.Logic.FOL.mem_termSymbols_func_iff]
    · simp only [Term.relabel, Cslib.Logic.FOL.mem_termSymbols_func_iff]
      exact Or.inr ⟨i, hg⟩

private theorem groundAtom_args_mem_herbrandUniverse {L : Language} (P : DisjunctiveProgram L)
    {r : DisjunctiveRule (RuleAtom L ℕ)} (hr : r ∈ P)
    (σ : r.variables → P.herbrandUniverse) (a : {a // a ∈ r.atoms}) (i : Fin a.val.arity) :
    (r.groundAtom (Subtype.val ∘ σ) a).args i ∈ P.herbrandUniverse := by
  dsimp only [DisjunctiveRule.groundAtom]
  apply subst_mem_herbrandUniverse P _ (Subtype.val ∘ σ) _ (fun x ↦ (σ x).property)
  intro n f hf
  have hf' : Sum.inl ⟨n, f⟩ ∈
      Cslib.Logic.FOL.termSymbols ((a.val.args i).relabel (Sum.inl (β := Fin 0))) :=
    (@termSymbols_restrictVar L ℕ _ (Classical.decEq ℕ) (a.val.args i) _) ▸ hf
  classical
  rw [SafeNormalProgram.usesFunction_iff]
  refine ⟨r.carrier, Finset.mem_image.mpr ⟨r, hr, rfl⟩, a.val, ?_, i, hf'⟩
  exact Or.inr (Or.inl a.property)

private theorem mem_herbrandUniverse_of_mem_ground_head {L : Language} (P : DisjunctiveProgram L)
    {s : DisjunctiveRule (RuleAtom L Empty)} (hs : s ∈ P.ground)
    {a : RuleAtom L Empty} (ha : a ∈ s.head) (i : Fin a.arity) :
    a.args i ∈ P.herbrandUniverse := by
  classical
  obtain ⟨r, hr, σ, rfl⟩ := hs
  dsimp only [DisjunctiveRule.groundInstance] at ha
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
  exact groundAtom_args_mem_herbrandUniverse P hr σ
    ⟨b.val, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl b.property)))⟩ i

private theorem ground_head_eq_singleton {L : Language} {P : DisjunctiveProgram L}
    (hnorm : P.IsNormal) {s : DisjunctiveRule (RuleAtom L Empty)} (hs : s ∈ P.ground) :
    ∃ a, s.head = {a} := by
  classical
  obtain ⟨r, hr, σ, rfl⟩ := hs
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp (hnorm r hr)
  have ha₀mem : a₀ ∈ r.head := ha₀ ▸ Finset.mem_singleton_self a₀
  refine ⟨r.groundAtom (Subtype.val ∘ σ)
    ⟨a₀, Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha₀mem)))⟩, ?_⟩
  ext b
  simp only [DisjunctiveRule.groundInstance, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have heq : a = a₀ := by simpa [ha₀] using ha
    subst heq
    rfl
  · rintro rfl
    exact ⟨a₀, ha₀mem, rfl⟩

private theorem reduct_head_eq_singleton {L : Language} {P : DisjunctiveProgram L}
    (hnorm : P.IsNormal) {M : Set (RuleAtom L Empty)}
    {s : DisjunctiveRule (RuleAtom L Empty)} (hs : s ∈ disjunctiveReduct P.ground M) :
    ∃ a, s.head = {a} := by
  obtain ⟨r, hr, -, rfl⟩ := hs
  change ∃ a, r.head = {a}
  exact ground_head_eq_singleton hnorm hr

private theorem disjunctivePositiveModel_iff_isModel_definiteReduct {L : Language}
    {P : DisjunctiveProgram L} (hnorm : P.IsNormal) (M J : Set (RuleAtom L Empty)) :
    DisjunctivePositiveModel (disjunctiveReduct P.ground M) J ↔
      IsModel (disjunctiveDefiniteReduct P.ground M) J := by
  classical
  constructor
  · intro hJ c hc hbody
    obtain ⟨r, hr, hhead, hcbody⟩ := hc
    obtain ⟨a, ha, haJ⟩ := hJ r hr fun b hb ↦ hbody b (hcbody ▸ Finset.mem_toList.mpr hb)
    rw [hhead, Finset.mem_singleton] at ha
    exact ha ▸ haJ
  · intro hJ r hr hpos
    obtain ⟨a, ha⟩ := reduct_head_eq_singleton hnorm hr
    have haJ : a ∈ J := hJ ⟨a, r.pos.toList⟩ ⟨r, hr, ha, rfl⟩
      fun b hb ↦ hpos b (Finset.mem_toList.mp hb)
    exact ⟨a, ha ▸ Finset.mem_singleton_self a, haJ⟩

private theorem normal_least_proof {L : Language} {P : DisjunctiveProgram L}
    (hnorm : P.IsNormal) (M : Set (RuleAtom L Empty)) :
    IsLeast {J | DisjunctivePositiveModel (disjunctiveReduct P.ground M) J}
      (leastModel (disjunctiveDefiniteReduct P.ground M)) := by
  have heq : {J | DisjunctivePositiveModel (disjunctiveReduct P.ground M) J} =
      {J | IsModel (disjunctiveDefiniteReduct P.ground M) J} :=
    Set.ext fun J ↦ disjunctivePositiveModel_iff_isModel_definiteReduct hnorm M J
  rw [heq]
  exact (leastModel_characterization (disjunctiveDefiniteReduct P.ground M)).2.1

private theorem isInterpretation_leastModel_definiteReduct {L : Language}
    (P : DisjunctiveProgram L) (M : Set (RuleAtom L Empty)) :
    P.IsInterpretation (leastModel (disjunctiveDefiniteReduct P.ground M)) := by
  let H : Set (RuleAtom L Empty) := {a | ∀ i, a.args i ∈ P.herbrandUniverse}
  have hH : IsModel (disjunctiveDefiniteReduct P.ground M) H := by
    rintro c ⟨s, ⟨r, hr, -, rfl⟩, hhead, -⟩ _
    have hmem : c.head ∈ r.head := by
      change c.head ∈ ({r with neg := ∅} : DisjunctiveRule _).head
      rw [hhead]
      exact Finset.mem_singleton_self c.head
    exact fun i ↦ mem_herbrandUniverse_of_mem_ground_head P hr hmem i
  exact (leastModel_characterization (disjunctiveDefiniteReduct P.ground M)).2.1.2 hH

private theorem normal_stable_iff_proof {L : Language} {P : DisjunctiveProgram L}
    (hnorm : P.IsNormal) (M : Set (RuleAtom L Empty)) :
    (P.IsInterpretation M ∧ Minimal (DisjunctivePositiveModel (disjunctiveReduct P.ground M)) M) ↔
      M = leastModel (disjunctiveDefiniteReduct P.ground M) := by
  have hleast := normal_least_proof hnorm M
  constructor
  · rintro ⟨_, hmin⟩
    exact Set.Subset.antisymm (hmin.2 hleast.1 (hleast.2 hmin.1)) (hleast.2 hmin.1)
  · intro hEq
    refine ⟨hEq ▸ isInterpretation_leastModel_definiteReduct P M, ?_⟩
    have hM : IsLeast {J | DisjunctivePositiveModel (disjunctiveReduct P.ground M) J} M := by
      rwa [← hEq] at hleast
    exact ⟨hM.1, fun J hJ _ ↦ hM.2 hJ⟩

private theorem disjunctivePositiveModel_iff_groundIsModel_normalReduct {L : Language}
    {P : DisjunctiveProgram L} (hnorm : P.IsNormal) (M J : Set (RuleAtom L Empty)) :
    DisjunctivePositiveModel (disjunctiveReduct P.ground M) J ↔
      GroundIsModel (groundReduct (disjunctiveNormalGround P.ground) M) J := by
  classical
  rw [groundIsModel_iff]
  constructor
  · intro hJ s hs
    obtain ⟨hsneg, r₀, hr₀, hhead, hpos, hneg⟩ := mem_groundReduct_iff.mp hs
    obtain ⟨r, hr, a, hrhead, rfl⟩ := hr₀
    by_cases hp : ∀ b ∈ s.pos, b ∈ J
    · have hposr : ∀ b ∈ r.pos, b ∈ J := fun b hb ↦ hp b (hpos ▸ hb)
      obtain ⟨a', ha', ha'J⟩ := hJ {r with neg := ∅} ⟨r, hr, hneg, rfl⟩ hposr
      have haeq : a' = a := by simpa [hrhead] using ha'
      exact Or.inl ⟨a, haeq ▸ ha'J, hhead.symm⟩
    · push Not at hp
      exact Or.inr (Or.inr hp)
  · intro hJ s hs hpos
    obtain ⟨r, hr, hneg, rfl⟩ := hs
    obtain ⟨a, ha⟩ := ground_head_eq_singleton hnorm hr
    let s₀ : NormalRule (RuleAtom L Empty) := ⟨some a, r.pos, ∅⟩
    have hs₀ : s₀ ∈ groundReduct (disjunctiveNormalGround P.ground) M :=
      mem_groundReduct_iff.mpr ⟨rfl, ⟨some a, r.pos, r.neg⟩, ⟨r, hr, a, ha, rfl⟩, rfl, rfl, hneg⟩
    rcases hJ s₀ hs₀ with ⟨a', ha'J, hh⟩ | ⟨b, hb, -⟩ | ⟨b, hb, hbJ⟩
    · have heq : a' = a := Option.some.inj hh.symm
      exact ⟨a, by simp [ha], heq ▸ ha'J⟩
    · exact (Finset.notMem_empty b hb).elim
    · exact (hbJ (hpos b hb)).elim

private theorem normal_answerSet_iff_proof {L : Language} {P : DisjunctiveProgram L}
    (hnorm : P.IsNormal) (M : Set (RuleAtom L Empty)) :
    (P.IsInterpretation M ∧ Minimal (DisjunctivePositiveModel (disjunctiveReduct P.ground M)) M) ↔
      GroundIsAnswerSet (disjunctiveNormalGround P.ground) M := by
  rw [groundIsAnswerSet_iff_minimal_reduct]
  have hpred : DisjunctivePositiveModel (disjunctiveReduct P.ground M) =
      GroundIsModel (groundReduct (disjunctiveNormalGround P.ground) M) :=
    funext fun J ↦ propext (disjunctivePositiveModel_iff_groundIsModel_normalReduct hnorm M J)
  rw [← hpred]
  constructor
  · exact And.right
  · intro hmin
    have hleast := normal_least_proof hnorm M
    have hEq : M = leastModel (disjunctiveDefiniteReduct P.ground M) :=
      Set.Subset.antisymm (hmin.2 hleast.1 (hleast.2 hmin.1)) (hleast.2 hmin.1)
    exact (normal_stable_iff_proof hnorm M).mpr hEq

private def isStable {L : Language} (P : DisjunctiveProgram L)
    (M : Set (RuleAtom L Empty)) : Prop :=
  P.IsInterpretation M ∧ Minimal (DisjunctivePositiveModel (disjunctiveReduct P.ground M)) M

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
noncomputable def disjunctiveStableModelSemantics {L : Language} (P : DisjunctiveProgram L) :
    DisjunctiveStableModelSemantics P where
  stable := isStable P
  stable_iff _ := Iff.rfl
  ground_countable := ground_countable_proof P
  consistent := ∃ M, isStable P M
  consistent_iff := Iff.rfl
  inconsistent := ¬ ∃ M, isStable P M
  inconsistent_iff := Iff.rfl
  skeptical φ := ∀ M, isStable P M → P.Realizes M φ
  skeptical_iff _ := Iff.rfl
  credulous φ := ∃ M, isStable P M ∧ P.Realizes M φ
  credulous_iff _ := Iff.rfl
  normal_least hnorm M := normal_least_proof hnorm M
  normal_stable_iff hnorm M := normal_stable_iff_proof hnorm M
  normal_answerSet_iff hnorm M := normal_answerSet_iff_proof hnorm M

end Cslib.LogicProgramming

end
