/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Bundled
public import Mathlib.SetTheory.ZFC.Ordinal
public import MathlibExt.ModelTheory.SetTheory.Zermelo

import Mathlib.ModelTheory.Satisfiability

/-!
# Bi-interpretation in Zermelo set theory

Zermelo set theory has well-founded bi-interpretable, nonisomorphic models and logically
distinct bi-interpretable extensions. In any model of ZF, bounding the singleton chains in
transitive sets gives a definable inner model of Z containing all internal ordinals and
failing replacement. The proof was promoted from this repository's FormalizedPapers
formalization of Freire and Hamkins, *Bi-interpretation in weak set theories*, Theorem 23.
-/

open FirstOrder CategoryTheory

namespace FirstOrder.Language.SetMembership

universe u v

@[expose] public section

/-- A type with a Mathlib structure in the pure membership language. -/
abbrev MembershipStructure.{w} : Type (w + 1) :=
  Bundled (fun M : Type w => setMembershipLanguage.Structure M)

/-- The binary membership relation of a bundled structure. -/
abbrev MembershipStructure.mem (M : MembershipStructure) : M → M → Prop :=
  @memRel M M.str

/-- The induced membership structure on a subclass. -/
abbrev MembershipStructure.restrict (M : MembershipStructure.{u}) (D : Set M) :
    MembershipStructure.{u} :=
  ⟨D, membershipStructure (fun x y => M.mem x.val y.val)⟩

/-- Restriction to a subclass agrees with the structure induced by the corresponding Mathlib
substructure. Closure under function symbols is vacuous in the pure membership language. -/
theorem MembershipStructure.restrict_str_eq_inducedStructure (M : MembershipStructure.{u})
    (D : Set M) :
    (M.restrict D).str = Substructure.inducedStructure
      (S := { carrier := D, fun_mem := fun f => Empty.elim f }) := by
  refine Structure.ext ?_ ?_
  · funext n f
    exact Empty.elim f
  · funext n r xs
    rcases r with ⟨hr⟩
    subst hr
    apply propext
    change M.mem (xs 0).val (xs 1).val ↔
      @Structure.RelMap _ M M.str _ membershipSymbol (Subtype.val ∘ xs)
    rw [relMap_membershipSymbol]
    rfl

/-- Closure of a subclass under taking members of its elements in the ambient structure. -/
def MembershipStructure.IsTransitiveClass (M : MembershipStructure.{u}) (D : Set M) : Prop :=
  ∀ x y, M.mem x y → y ∈ D → x ∈ D

/-- The internal criterion for an ordinal is a transitive set of transitive sets.
Membership induction gives the usual ordinal criterion in models of Zermelo set theory. -/
def MembershipStructure.IsInternalOrdinal (M : MembershipStructure.{u}) (x : M) : Prop :=
  M.IsTransitiveClass {y | M.mem y x} ∧
    ∀ y, M.mem y x → M.IsTransitiveClass {z | M.mem z y}

/-- Tuple representatives and a decoding map. IsInterpretation imposes definability and surjectivity;
equality of decoded values supplies the quotient relation of Definition 2. -/
structure ModelCoding (M : MembershipStructure.{u}) (N : MembershipStructure.{v}) where
  /-- The finite length of a tuple of representatives. -/
  arity : ℕ
  /-- The admissible tuples; interpretation requires this domain to be definable. -/
  domain : (Fin arity → M.α) → Prop
  /-- Decode a representative; interpretation requires surjectivity and definable kernel. -/
  decode : {x // domain x} → N.α

/-- The kernel of decoding, restricted to two valid tuples of representatives. -/
def ModelCoding.Equality {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (x : Fin 2 × Fin I.arity → M.α) : Prop :=
  ∃ (hx : I.domain (fun i => x (0, i))) (hy : I.domain (fun i => x (1, i))),
    I.decode ⟨fun i => x (0, i), hx⟩ = I.decode ⟨fun i => x (1, i), hy⟩

/-- Membership pulled back along decoding, restricted to valid tuples. -/
def ModelCoding.Membership {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (x : Fin 2 × Fin I.arity → M.α) : Prop :=
  ∃ (hx : I.domain (fun i => x (0, i))) (hy : I.domain (fun i => x (1, i))),
    N.mem (I.decode ⟨fun i => x (0, i), hx⟩) (I.decode ⟨fun i => x (1, i), hy⟩)

/-- Interpretation by a definable tuple domain and definable quotient relations (Definition 2).
Each defining formula may use finitely many parameters from the ambient structure. -/
def ModelCoding.IsInterpretation {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) : Prop :=
  Function.Surjective I.decode ∧ Set.univ.Definable setMembershipLanguage {x | I.domain x} ∧
    Set.univ.Definable setMembershipLanguage {x | I.Equality x} ∧
    Set.univ.Definable setMembershipLanguage {x | I.Membership x}

/-- The graph on representatives of decoding through I and then J. It is a relation, as required for quotient
interpretations in §2. -/
def ModelCoding.RoundTrip {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (I : ModelCoding M N) (J : ModelCoding N M)
    (x : Unit ⊕ (Fin J.arity × Fin I.arity) → M.α) : Prop :=
  ∃ h : ∀ j, I.domain (fun i => x (.inr (j, i))),
    ∃ h' : J.domain (fun j => I.decode ⟨fun i => x (.inr (j, i)), h j⟩),
      J.decode ⟨fun j => I.decode ⟨fun i => x (.inr (j, i)), h j⟩, h'⟩ = x (.inl ())

/-- Two interpretations whose composite graphs are definable in both original models (Definition 4). -/
def MembershipStructure.BiInterpretable (M : MembershipStructure.{u}) (N : MembershipStructure.{v}) : Prop :=
  ∃ (I : ModelCoding M N) (J : ModelCoding N M),
    I.IsInterpretation ∧ J.IsInterpretation ∧
      Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} ∧
      Set.univ.Definable setMembershipLanguage {x | J.RoundTrip I x}

/-- A parameter-free syntactic interpretation scheme, fixed before quantifying over models. -/
structure InterpretationScheme where
  /-- The fixed finite tuple length for the interpretation. -/
  arity : ℕ
  /-- The formula defining the admissible tuples. -/
  domain : MembershipFormula (Fin arity)
  /-- The formula defining equality in the interpreted quotient. -/
  equality : MembershipFormula (Fin 2 × Fin arity)
  /-- The formula defining membership in the interpreted quotient. -/
  membership : MembershipFormula (Fin 2 × Fin arity)

/-- The formulas of a scheme define precisely the domain, equality and membership of a coding. -/
def InterpretationScheme.Realizes {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S : InterpretationScheme) (I : ModelCoding M N) : Prop :=
  ∃ h : S.arity = I.arity,
    (∀ x, I.domain x ↔ Formula.Realize (M := M) S.domain (x ∘ Fin.cast h)) ∧
    (∀ x, I.Equality x ↔ Formula.Realize (M := M) S.equality
      (fun i => x (i.1, Fin.cast h i.2))) ∧
    (∀ x, I.Membership x ↔ Formula.Realize (M := M) S.membership
      (fun i => x (i.1, Fin.cast h i.2)))

/-- A fixed first-order formula defines the composite decoding relation. -/
def UniformRoundTrip {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (I : ModelCoding M N) (J : ModelCoding N M) : Prop :=
  ∃ (hi : S.arity = I.arity) (hj : T.arity = J.arity),
    ∀ x, I.RoundTrip J x ↔ Formula.Realize (M := M) φ (fun i => match i with
      | .inl z => x (.inl z)
      | .inr (j, k) => x (.inr (Fin.cast hj j, Fin.cast hi k)))

/-- The same two schemes and composite formulas work in every model of both theories.
This is the uniform semantic presentation of Definition 6. -/
def UniformBiInterpretation (T₁ T₂ : MembershipTheory)
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity))) : Prop :=
  (∀ M : MembershipStructure.{u}, (Nonempty M ∧ M ⊨ T₁) →
    ∃ (N : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
      (Nonempty N ∧ N ⊨ T₂) ∧
        Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        S.Realizes I ∧ T.Realizes J ∧ UniformRoundTrip S T φ I J ∧
          UniformRoundTrip T S ψ J I) ∧
  (∀ N : MembershipStructure.{u}, (Nonempty N ∧ N ⊨ T₂) →
    ∃ (M : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
      (Nonempty M ∧ M ⊨ T₁) ∧
        Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        S.Realizes I ∧ T.Realizes J ∧ UniformRoundTrip S T φ I J ∧
          UniformRoundTrip T S ψ J I)

/-- Theory-level bi-interpretability by fixed schemes and fixed definable inverse relations (§3). -/
def BiInterpretableTheories (T₁ T₂ : MembershipTheory) : Prop :=
  ∃ (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity))),
    UniformBiInterpretation.{u} T₁ T₂ S T φ ψ

/-- The theories have different classes of nonempty models, not just different axiom lists. -/
def LogicallyDistinct (T₁ T₂ : MembershipTheory) : Prop :=
  ¬ ∀ M : MembershipStructure.{u},
    (Nonempty M ∧ M ⊨ T₁) ↔ (Nonempty M ∧ M ⊨ T₂)

/-- Any bi-interpretable nonempty models of the theory are isomorphic (§6). -/
def SemanticallyTight (T : MembershipTheory) : Prop :=
  ∀ M N : MembershipStructure.{u},
    (Nonempty M ∧ M ⊨ T) → (Nonempty N ∧ N ⊨ T) →
    M.BiInterpretable N → Nonempty (M ≃[setMembershipLanguage] N)

/-- The two-model consequence of solidity: mutual interpretations with one definable
composite force the two models to be isomorphic. -/
def SemanticallySolid (T : MembershipTheory) : Prop :=
  ∀ (M N : MembershipStructure.{u}) (I : ModelCoding M N) (J : ModelCoding N M),
    (Nonempty M ∧ M ⊨ T) → (Nonempty N ∧ N ⊨ T) →
    I.IsInterpretation → J.IsInterpretation →
    Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} →
      Nonempty (M ≃[setMembershipLanguage] N)

/-- Bi-interpretable extensions have the same semantic consequences (§6). -/
def Tight (T : MembershipTheory) : Prop :=
  ∀ T₁ T₂ : MembershipTheory, T ⊆ T₁ → T ⊆ T₂ →
    BiInterpretableTheories.{u} T₁ T₂ → ¬LogicallyDistinct.{u} T₁ T₂

/-- The unary coding of a subclass by inclusion. Definability of the subclass makes this an
interpretation; decoding sends its sole coordinate to the same element of the restriction. -/
abbrev inclusionCoding (M : MembershipStructure.{u}) (D : Set M.α) :
    ModelCoding M (M.restrict D) where
  arity := 1
  domain v := v 0 ∈ D
  decode v := ⟨v.val 0, v.property⟩

/-- Mathlib's universe of sets as a bundled first-order membership structure. -/
abbrev zfSetMembershipStructure.{w} : MembershipStructure.{w + 1} :=
  ⟨ZFSet.{w}, membershipStructure (· ∈ ·)⟩

/-- The bundled first-order structure uses the membership relation of Mathlib's ZF sets. -/
theorem zfSetMembershipStructure_mem (x y : ZFSet.{u}) :
    zfSetMembershipStructure.mem x y ↔ x ∈ y :=
  Iff.rfl

/-- On Mathlib's ZF sets, the members of a set form a transitive class exactly when the set is
transitive. -/
theorem isTransitiveClass_zfSet_iff (x : ZFSet.{u}) :
    zfSetMembershipStructure.IsTransitiveClass {y | y ∈ x} ↔ x.IsTransitive := by
  rw [ZFSet.isTransitive_iff_mem_trans]
  exact ⟨fun h _ _ hab hb => h _ _ hab hb, fun h _ _ hab hb => h hab hb⟩

/-- The internal ordinal criterion agrees with Mathlib's ordinal predicate on ZF sets. -/
theorem isInternalOrdinal_zfSet_iff (x : ZFSet.{u}) :
    zfSetMembershipStructure.IsInternalOrdinal x ↔ x.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr (isTransitiveClass_zfSet_iff x) (forall_congr' fun y =>
    imp_congr_right fun _ => isTransitiveClass_zfSet_iff y)

/-- Realization by a parameter-free scheme and surjective decoding give an interpretation. -/
theorem InterpretationScheme.Realizes.isInterpretation {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    {S : InterpretationScheme} {I : ModelCoding M N}
    (hS : S.Realizes I) (hI : Function.Surjective I.decode) : I.IsInterpretation := by
  obtain ⟨h, hd, he, hm⟩ := hS
  have hp {α : Type} (φ : MembershipFormula α) (p : (α → M.α) → Prop)
      (hp : ∀ x, p x ↔ φ.Realize x) :
      Set.univ.Definable setMembershipLanguage {x | p x} := by
    apply Set.Definable.mono (B := Set.univ) _ (Set.empty_subset _)
    apply Set.empty_definable_iff.mpr
    exact ⟨φ, Set.ext (fun x => hp x)⟩
  refine ⟨hI, ?_, ?_, ?_⟩
  · apply hp (S.domain.relabel (Fin.cast h)) I.domain
    intro x
    exact (hd x).trans Formula.realize_relabel.symm
  · apply hp (S.equality.relabel (fun i => (i.1, Fin.cast h i.2))) I.Equality
    intro x
    exact (he x).trans Formula.realize_relabel.symm
  · apply hp (S.membership.relabel (fun i => (i.1, Fin.cast h i.2))) I.Membership
    intro x
    exact (hm x).trans Formula.realize_relabel.symm

/-- A fixed formula for a composite decoding relation gives its definability with parameters. -/
theorem UniformRoundTrip.definable {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    {S T : InterpretationScheme}
    {φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity))}
    {I : ModelCoding M N} {J : ModelCoding N M} (h : UniformRoundTrip S T φ I J) :
    Set.univ.Definable setMembershipLanguage {x | I.RoundTrip J x} := by
  obtain ⟨hi, hj, hφ⟩ := h
  let f : Unit ⊕ (Fin T.arity × Fin S.arity) → Unit ⊕ (Fin J.arity × Fin I.arity) :=
    Sum.map id (fun p => (Fin.cast hj p.1, Fin.cast hi p.2))
  apply Set.Definable.mono (B := Set.univ) _ (Set.empty_subset _)
  apply Set.empty_definable_iff.mpr
  refine ⟨φ.relabel f, Set.ext (fun v => ?_)⟩
  change I.RoundTrip J v ↔ Formula.Realize (φ.relabel f) v
  rw [Formula.realize_relabel]
  have he : v ∘ f = (fun i => match i with
      | .inl z => v (.inl z)
      | .inr (j, k) => v (.inr (Fin.cast hj j, Fin.cast hi k))) := by
    funext i
    cases i with
    | inl z => rfl
    | inr z => cases z; rfl
  rw [he]
  exact hφ v

/-- Two realized schemes and two realized composite formulas give a bi-interpretation. -/
theorem biInterpretable_of_uniformWitness {M : MembershipStructure.{u}} {N : MembershipStructure.{v}}
    (S T : InterpretationScheme)
    (φ : MembershipFormula (Unit ⊕ (Fin T.arity × Fin S.arity)))
    (ψ : MembershipFormula (Unit ⊕ (Fin S.arity × Fin T.arity)))
    (I : ModelCoding M N) (J : ModelCoding N M)
    (hI : Function.Surjective I.decode) (hJ : Function.Surjective J.decode)
    (hS : S.Realizes I) (hT : T.Realizes J)
    (hφ : UniformRoundTrip S T φ I J) (hψ : UniformRoundTrip T S ψ J I) : M.BiInterpretable N := by
  exact ⟨I, J, hS.isInterpretation hI, hT.isInterpretation hJ, hφ.definable, hψ.definable⟩

/-- Model bi-interpretability is symmetric. -/
theorem MembershipStructure.BiInterpretable.symm {M : MembershipStructure.{u}}
    {N : MembershipStructure.{v}} (h : M.BiInterpretable N) : N.BiInterpretable M := by
  obtain ⟨I, J, hI, hJ, hIJ, hJI⟩ := h
  exact ⟨J, I, hJ, hI, hJI, hIJ⟩

/-- The two-model consequence of solidity implies semantic tightness. -/
theorem SemanticallySolid.semanticallyTight {T : MembershipTheory} (h : SemanticallySolid.{u} T) :
    SemanticallyTight.{u} T := by
  intro M N hM hN hMN
  obtain ⟨I, J, hI, hJ, hIJ, _⟩ := hMN
  exact h M N I J hM hN hI hJ hIJ

end

private abbrev ofRel (M : Type u) (E : M → M → Prop) : MembershipStructure.{u} :=
  ⟨M, membershipStructure E⟩

private abbrev MembershipStructure.Realize (M : MembershipStructure.{u}) {α : Type}
    (φ : MembershipFormula α) (v : α → M) : Prop :=
  @FirstOrder.Language.Formula.Realize setMembershipLanguage M M.str α φ v

private def MembershipStructure.Models (M : MembershipStructure.{u}) (T : MembershipTheory) : Prop :=
  Nonempty M ∧ ∀ σ ∈ T, M.Realize σ Empty.elim

private theorem realize_sentence (M : MembershipStructure.{u}) (φ : MembershipSentence) :
    M.Realize φ Empty.elim ↔ @Sentence.Realize _ M M.str φ := by
  let := M.str
  rw [Sentence.Realize]
  exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

private theorem models_iff (M : MembershipStructure.{u}) (T : MembershipTheory) :
    M.Models T ↔ Nonempty M ∧ @Theory.Model _ M M.str T := by
  let := M.str
  rw [Theory.model_iff]
  exact and_congr_right fun _ => forall_congr' fun φ =>
    imp_congr_right fun _ => realize_sentence M φ

private abbrev MembershipStructure.Definable (M : MembershipStructure.{u}) {α : Type}
    (p : (α → M) → Prop) : Prop :=
  @Set.Definable M Set.univ setMembershipLanguage M.str α {v | p v}

private def MembershipStructure.Isomorphic (M : MembershipStructure.{u})
    (N : MembershipStructure.{v}) : Prop :=
  ∃ f : M ≃ N, ∀ x y, N.mem (f x) (f y) ↔ M.mem x y

private theorem realize_sentence_bounded (M : MembershipStructure.{u}) (φ : MembershipSentence) :
    M.Realize φ Empty.elim ↔ BoundedFormula.Realize φ Empty.elim (Fin.elim0 : Fin 0 → M) := by
  change BoundedFormula.Realize φ Empty.elim default ↔ _
  rw [show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]

private theorem universe_extensionality : zfSetMembershipStructure.{u}.Realize extensionalitySentence Empty.elim := by
  rw [realize_sentence, realize_extensionalitySentence]
  exact fun _ _ h => ZFSet.ext h

private theorem universe_empty : zfSetMembershipStructure.{u}.Realize emptySentence Empty.elim := by
  rw [realize_sentence, realize_emptySentence]
  exact ⟨∅, fun x => ZFSet.notMem_empty x⟩

private theorem universe_pairing : zfSetMembershipStructure.{u}.Realize pairingSentence Empty.elim := by
  rw [realize_sentence, realize_pairingSentence]
  intro x y
  refine ⟨{x, y}, fun z => ?_⟩
  change z ∈ ({x, y} : ZFSet) ↔ z = x ∨ z = y
  simp

private theorem universe_union : zfSetMembershipStructure.{u}.Realize unionSentence Empty.elim := by
  rw [realize_sentence, realize_unionSentence]
  intro x
  refine ⟨ZFSet.sUnion x, fun z => ?_⟩
  change z ∈ ZFSet.sUnion x ↔ ∃ a : ZFSet, a ∈ x ∧ z ∈ a
  simp

private theorem universe_powerset : zfSetMembershipStructure.{u}.Realize powersetSentence Empty.elim := by
  rw [realize_sentence, realize_powersetSentence]
  intro x
  refine ⟨ZFSet.powerset x, fun z => ?_⟩
  change z ∈ ZFSet.powerset x ↔ ∀ a : ZFSet, a ∈ z → a ∈ x
  simp [ZFSet.subset_def]

private theorem universe_infinity : zfSetMembershipStructure.{u}.Realize infinitySentence Empty.elim := by
  rw [realize_sentence, realize_infinitySentence]
  refine ⟨ZFSet.omega, ⟨∅, ZFSet.notMem_empty, ZFSet.omega_zero⟩, ?_⟩
  intro x hx
  refine ⟨insert x x, fun y => ?_, ZFSet.omega_succ hx⟩
  change y ∈ (insert x x : ZFSet) ↔ y ∈ x ∨ y = x
  simp [or_comm]

private theorem universe_separation (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    zfSetMembershipStructure.{u}.Realize (separationSentence n φ) Empty.elim := by
  rw [realize_sentence, realize_separationSentence]
  intro a x
  let p : ZFSet.{u} → Prop := fun z => zfSetMembershipStructure.Realize φ (Sum.elim a (fun _ => z))
  refine ⟨x.sep p, fun z => ?_⟩
  change z ∈ x.sep p ↔ z ∈ x ∧ p z
  exact ZFSet.mem_sep

private theorem universe_induction (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    zfSetMembershipStructure.{u}.Realize (inductionSentence n φ) Empty.elim := by
  rw [realize_sentence, realize_inductionSentence]
  intro a h x
  exact ZFSet.inductionOn x h
private theorem definable_finite_parameters (M : MembershipStructure.{u}) {α : Type}
    (p : (α → M.α) → Prop) :
    M.Definable p ↔
      ∃ (n : ℕ) (a : Fin n → M.α) (φ : MembershipFormula (Fin n ⊕ α)),
        ∀ v, p v ↔ M.Realize φ (Sum.elim a v) := by
  classical
  let := M.str
  change Set.univ.Definable setMembershipLanguage {v | p v} ↔ _
  constructor
  · intro hp
    obtain ⟨A, _, hA⟩ := Set.definable_iff_finitely_definable.mp hp
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
    let e := Fintype.equivFin (A : Set M.α)
    refine ⟨Fintype.card (A : Set M.α), fun i => (e.symm i).val,
      φ.relabel (Sum.map e id), ?_⟩
    intro v
    change p v ↔ (φ.relabel (Sum.map e id)).Realize _
    rw [Formula.realize_relabel]
    have hv : Sum.elim (fun i => (e.symm i).val) v ∘ Sum.map e id = Sum.elim Subtype.val v := by
      funext i
      cases i <;> simp
    rw [hv]
    exact Set.ext_iff.mp hφ v
  · rintro ⟨n, a, φ, hφ⟩
    rw [Set.definable_iff_exists_formula_sum]
    refine ⟨φ.relabel (Sum.map (fun i => (⟨a i, Set.mem_univ _⟩ : Set.univ)) id), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    rw [hφ v]
    change M.Realize φ (Sum.elim a v) ↔ M.Realize φ _
    have h : Sum.elim Subtype.val v ∘
        Sum.map (fun i => (⟨a i, Set.mem_univ _⟩ : Set.univ)) id = Sum.elim a v := by
      funext i
      cases i <;> rfl
    rw [h]

private theorem MembershipStructure.definable_eq (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    M.Definable (fun v => v i = v j) := by
  let := M.str
  exact ⟨(Term.var i).equal (Term.var j), rfl⟩

private theorem MembershipStructure.definable_mem (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    M.Definable (fun v => M.mem (v i) (v j)) := by
  let := M.str
  refine ⟨(setMembershipLanguage.lhomWithConstants Set.univ).onFormula
    (membershipSymbol.formula₂ (.var i) (.var j)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, LHom.realize_onFormula, Formula.realize_rel₂,
    Term.realize_var]
  rfl

private theorem MembershipStructure.definable_and (M : MembershipStructure.{u}) {α : Type}
    {p q : (α → M.α) → Prop} (hp : M.Definable p) (hq : M.Definable q) :
    M.Definable (fun v => p v ∧ q v) := by
  let := M.str
  exact Set.Definable.inter hp hq

private theorem MembershipStructure.definable_not (M : MembershipStructure.{u}) {α : Type}
    {p : (α → M.α) → Prop} (hp : M.Definable p) :
    M.Definable (fun v => ¬p v) := by
  let := M.str
  exact Set.Definable.compl hp

private theorem MembershipStructure.definable_reindex (M : MembershipStructure.{u}) {α β : Type}
    {p : (α → M.α) → Prop} (hp : M.Definable p) (f : α → β) :
    M.Definable (fun v => p (v ∘ f)) := by
  let := M.str
  exact Set.Definable.preimage_comp f hp

private theorem MembershipStructure.definable_exists (M : MembershipStructure.{u}) {α : Type}
    {p : ((α ⊕ Unit) → M.α) → Prop} (hp : M.Definable p) :
    M.Definable (fun v => ∃ x, p (Sum.elim v (fun _ => x))) := by
  let := M.str
  have h := Set.Definable.exists_of_finite hp
  change Set.univ.Definable setMembershipLanguage {v | ∃ x, p (Sum.elim v (fun _ => x))}
  have heq : {v | ∃ x, p (Sum.elim v (fun _ => x))} =
      {v | ∃ a : Unit → M.α, p (Sum.elim v a)} := by
    ext v
    exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩,
      fun ⟨x, hx⟩ => ⟨x (), by convert hx using 1⟩⟩
  rw [heq]
  exact h

private theorem MembershipStructure.definable_forall (M : MembershipStructure.{u}) {α : Type}
    {p : ((α ⊕ Unit) → M.α) → Prop} (hp : M.Definable p) :
    M.Definable (fun v => ∀ x, p (Sum.elim v (fun _ => x))) := by
  let := M.str
  have h := Set.Definable.forall_of_finite hp
  change Set.univ.Definable setMembershipLanguage {v | ∀ x, p (Sum.elim v (fun _ => x))}
  have heq : {v | ∀ x, p (Sum.elim v (fun _ => x))} =
      {v | ∀ a : Unit → M.α, p (Sum.elim v a)} := by
    ext v
    exact ⟨fun hx x => by simpa using hx (x ()), fun hx x => hx (fun _ => x)⟩
  rw [heq]
  exact h

private theorem MembershipStructure.definable_or (M : MembershipStructure.{u}) {α : Type}
    {p q : (α → M.α) → Prop} (hp : M.Definable p) (hq : M.Definable q) :
    M.Definable (fun v => p v ∨ q v) := by
  let := M.str
  exact Set.Definable.union hp hq

private theorem MembershipStructure.definable_imp (M : MembershipStructure.{u}) {α : Type}
    {p q : (α → M.α) → Prop} (hp : M.Definable p) (hq : M.Definable q) :
    M.Definable (fun v => p v → q v) := by
  classical
  have h := M.definable_or (M.definable_not hp) hq
  simpa only [imp_iff_not_or] using h

private theorem MembershipStructure.definable_iff (M : MembershipStructure.{u}) {α : Type}
    {p q : (α → M.α) → Prop} (hp : M.Definable p) (hq : M.Definable q) :
    M.Definable (fun v => p v ↔ q v) := by
  have h := M.definable_and (M.definable_imp hp hq) (M.definable_imp hq hp)
  simpa only [iff_def] using h

private def MembershipStructure.DefinableTerm (M : MembershipStructure.{u}) {α : Type}
    (f : (α → M.α) → M.α) : Prop :=
  @Set.DefinableFun M.α setMembershipLanguage M.str α Set.univ f

private theorem MembershipStructure.term_var (M : MembershipStructure.{u}) {α : Type} (i : α) :
    M.DefinableTerm (fun v => v i) := by
  let := M.str
  exact Set.DefinableFun.proj setMembershipLanguage

private theorem MembershipStructure.term_param (M : MembershipStructure.{u}) {α : Type} (x : M.α) :
    M.DefinableTerm (fun _ : α → M.α => x) := by
  let := M.str
  exact setMembershipLanguage.definableFun_const α (Set.mem_univ x)

private theorem MembershipStructure.term_eq (M : MembershipStructure.{u}) {α : Type}
    {f g : (α → M.α) → M.α} (hf : M.DefinableTerm f) (hg : M.DefinableTerm g) :
    M.Definable (fun v => f v = g v) := by
  let := M.str
  exact Set.DefinableFun.ofPred_eq hf hg

private theorem MembershipStructure.term_mem (M : MembershipStructure.{u}) {α : Type}
    {f g : (α → M.α) → M.α} (hf : M.DefinableTerm f) (hg : M.DefinableTerm g) :
    M.Definable (fun v => M.mem (f v) (g v)) := by
  let := M.str
  have hh : Set.univ.DefinableMap setMembershipLanguage (fun v => ![f v, g v]) := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
    · exact hf
    · exact hg
  exact Set.Definable.preimage_map hh (M.definable_mem (0 : Fin 2) 1)

private theorem universe_replacement (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Fin 2)) :
    zfSetMembershipStructure.{u}.Realize (replacementSentence n φ) Empty.elim := by
  classical
  rw [realize_sentence, realize_replacementSentence]
  intro a x h
  let f : ZFSet.{u} → ZFSet.{u} := fun y =>
    if hy : y ∈ x then (h y hy).choose else ∅
  let := Classical.allZFSetDefinable (fun v : Fin 1 → ZFSet.{u} => f (v 0))
  refine ⟨ZFSet.image f x, ?_⟩
  intro z
  change z ∈ ZFSet.image f x ↔ ∃ y, y ∈ x ∧ zfSetMembershipStructure.Realize φ (Sum.elim a ![y, z])
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simpa [f, hy] using (h y hy).choose_spec.1⟩
  · rintro ⟨y, hy, hz⟩
    refine ⟨y, hy, ?_⟩
    simpa [f, hy] using ((h y hy).choose_spec.2 z hz).symm

private theorem universe_zermelo : zfSetMembershipStructure.{u}.Models zermeloTheory := by
  refine ⟨inferInstance, ?_⟩
  intro σ hσ
  rcases hσ with (hσ | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact universe_extensionality
    · exact universe_empty
    · exact universe_pairing
    · exact universe_union
    · exact universe_powerset
    · exact universe_infinity
  · exact universe_separation n φ
  · exact universe_induction n φ

private theorem universe_zf : zfSetMembershipStructure.{u}.Models zfTheory := by
  refine ⟨inferInstance, ?_⟩
  intro σ hσ
  rcases hσ with hσ | ⟨n, φ, rfl⟩
  · exact universe_zermelo.2 σ hσ
  · exact universe_replacement n φ
private def UnaryDefinable (M : MembershipStructure.{u}) (p : M.α → Prop) : Prop :=
  M.Definable (fun v : Unit → M.α => p (v ()))

private def BinaryDefinable (M : MembershipStructure.{u}) (p : M.α → M.α → Prop) : Prop :=
  M.Definable (fun v : Fin 2 → M.α => p (v 0) (v 1))

private theorem model_zermelo_of_zf {M : MembershipStructure.{u}} (hM : M.Models zfTheory) :
    M.Models zermeloTheory :=
  ⟨hM.1, fun σ hσ => hM.2 σ (zermeloTheory_subset_zfTheory hσ)⟩

private theorem zermelo_extensionality {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x y : M.α} (h : ∀ z, M.mem z x ↔ M.mem z y) : x = y := by
  have he := hM.2 extensionalitySentence extensionalitySentence_mem_zermeloTheory
  exact (realize_extensionalitySentence M).mp ((realize_sentence M _).mp he) x y h

private theorem zermelo_empty_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    ∃ x, ∀ y, ¬M.mem y x := by
  apply (realize_emptySentence M).mp
  exact (realize_sentence M _).mp (hM.2 _ emptySentence_mem_zermeloTheory)

private theorem zermelo_pair_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x y : M.α) : ∃ p, ∀ z, M.mem z p ↔ z = x ∨ z = y := by
  apply (realize_pairingSentence M).mp _ x y
  exact (realize_sentence M _).mp (hM.2 _ pairingSentence_mem_zermeloTheory)

private theorem zermelo_union_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : ∃ y, ∀ z, M.mem z y ↔ ∃ a, M.mem a x ∧ M.mem z a := by
  apply (realize_unionSentence M).mp _ x
  exact (realize_sentence M _).mp (hM.2 _ unionSentence_mem_zermeloTheory)

private theorem zermelo_power_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : ∃ y, ∀ z, M.mem z y ↔ ∀ a, M.mem a z → M.mem a x := by
  apply (realize_powersetSentence M).mp _ x
  exact (realize_sentence M _).mp (hM.2 _ powersetSentence_mem_zermeloTheory)

private theorem zermelo_separate {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {p : M.α → Prop} (hp : UnaryDefinable M p) (x : M.α) :
    ∃ y, ∀ z, M.mem z y ↔ M.mem z x ∧ p z := by
  obtain ⟨n, a, φ, hφ⟩ := (definable_finite_parameters M _).mp hp
  have hsep := hM.2 (separationSentence n φ) (by
    exact Or.inl (Or.inr ⟨n, φ, rfl⟩))
  obtain ⟨y, hy⟩ := (realize_separationSentence M n φ).mp ((realize_sentence M _).mp hsep) a x
  refine ⟨y, fun z => (hy z).trans ?_⟩
  exact and_congr_right (fun _ => (hφ (fun _ => z)).symm)

private theorem zermelo_induction {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {p : M.α → Prop} (hp : UnaryDefinable M p)
    (h : ∀ x, (∀ y, M.mem y x → p y) → p x) : ∀ x, p x := by
  obtain ⟨n, a, φ, hφ⟩ := (definable_finite_parameters M _).mp hp
  have hind := hM.2 (inductionSentence n φ) (Or.inr ⟨n, φ, rfl⟩)
  have hh : ∀ x, (∀ y, M.mem y x → M.Realize φ (Sum.elim a (fun _ => y))) →
      M.Realize φ (Sum.elim a (fun _ => x)) := by
    intro x hx
    apply (hφ (fun _ => x)).mp
    apply h x
    exact fun y hy => (hφ (fun _ => y)).mpr (hx y hy)
  exact fun x => (hφ (fun _ => x)).mpr ((realize_inductionSentence M n φ).mp ((realize_sentence M _).mp hind) a hh x)

private theorem zf_replace {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {p : M.α → M.α → Prop} (hp : BinaryDefinable M p)
    (x : M.α) (hx : ∀ y, M.mem y x → ∃! z, p y z) :
    ∃ b, ∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ p y z := by
  obtain ⟨n, a, φ, hφ⟩ := (definable_finite_parameters M _).mp hp
  have hrep := hM.2 (replacementSentence n φ) (Or.inr ⟨n, φ, rfl⟩)
  have hh : ∀ y, M.mem y x → ∃ z, M.Realize φ (Sum.elim a ![y, z]) ∧
      ∀ w, M.Realize φ (Sum.elim a ![y, w]) → w = z := by
    intro y hy
    obtain ⟨z, hz, hu⟩ := hx y hy
    refine ⟨z, (hφ ![y, z]).mp hz, ?_⟩
    exact fun w hw => hu w ((hφ ![y, w]).mpr hw)
  obtain ⟨b, hb⟩ := (realize_replacementSentence M n φ).mp ((realize_sentence M _).mp hrep) a x hh
  refine ⟨b, fun z => (hb z).trans ?_⟩
  apply exists_congr
  intro y
  exact and_congr_right fun _ => (hφ ![y, z]).symm

private noncomputable def InternalEmpty (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.α := (zermelo_empty_exists hM).choose

private theorem internal_empty_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : ¬M.mem x (InternalEmpty M hM) :=
  (zermelo_empty_exists hM).choose_spec x

private noncomputable def InternalPair (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x y : M.α) : M.α := (zermelo_pair_exists hM x y).choose

private theorem internal_pair_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x y z : M.α) : M.mem z (InternalPair M hM x y) ↔ z = x ∨ z = y :=
  (zermelo_pair_exists hM x y).choose_spec z

private noncomputable def InternalUnion (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x : M.α) : M.α := (zermelo_union_exists hM x).choose

private theorem internal_union_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x z : M.α) : M.mem z (InternalUnion M hM x) ↔ ∃ y, M.mem y x ∧ M.mem z y :=
  (zermelo_union_exists hM x).choose_spec z

private noncomputable def InternalPower (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x : M.α) : M.α := (zermelo_power_exists hM x).choose

private theorem internal_power_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x z : M.α) : M.mem z (InternalPower M hM x) ↔ ∀ y, M.mem y z → M.mem y x :=
  (zermelo_power_exists hM x).choose_spec z

private theorem MembershipStructure.term_comp (M : MembershipStructure.{u}) {α β : Type} [Finite α]
    {f : (α → M.α) → M.α} {g : (β → M.α) → α → M.α}
    (hf : M.DefinableTerm f) (hg : ∀ i, M.DefinableTerm (fun v => g v i)) :
    M.DefinableTerm (fun v => f (g v)) := by
  let := M.str
  exact Set.DefinableFun.comp hg hf

private theorem MembershipStructure.definable_preimage (M : MembershipStructure.{u}) {α β : Type} [Finite α]
    {p : (α → M.α) → Prop} {f : (β → M.α) → α → M.α}
    (hp : M.Definable p) (hf : ∀ i, M.DefinableTerm (fun v => f v i)) :
    M.Definable (fun v => p (f v)) := by
  let := M.str
  exact Set.Definable.preimage_map hf hp

private theorem MembershipStructure.term_ite (M : MembershipStructure.{u}) {α : Type}
    {p : (α → M.α) → Prop} [DecidablePred p]
    {f g : (α → M.α) → M.α}
    (hp : M.Definable p) (hf : M.DefinableTerm f) (hg : M.DefinableTerm g) :
    M.DefinableTerm (fun v => if p v then f v else g v) := by
  let := M.str
  exact Set.DefinableFun.ite hp hf hg

private theorem MembershipStructure.definable_exists_term (M : MembershipStructure.{u}) {α : Type}
    {p : M.α → (α → M.α) → Prop}
    (hp : M.Definable (fun v : (α ⊕ Unit) → M.α =>
      p (v (.inr ())) (v ∘ Sum.inl))) :
    M.Definable (fun v => ∃ x, p x v) := by
  simpa only [Sum.elim_inr, Sum.elim_comp_inl] using M.definable_exists hp

private theorem MembershipStructure.definable_forall_term (M : MembershipStructure.{u}) {α : Type}
    {p : M.α → (α → M.α) → Prop}
    (hp : M.Definable (fun v : (α ⊕ Unit) → M.α =>
      p (v (.inr ())) (v ∘ Sum.inl))) :
    M.Definable (fun v => ∀ x, p x v) := by
  simpa only [Sum.elim_inr, Sum.elim_comp_inl] using M.definable_forall hp

private theorem MembershipStructure.definableTerm_of_graph (M : MembershipStructure.{u}) {α : Type}
    {f : (α → M.α) → M.α}
    (hf : M.Definable (fun v : Option α → M.α => f (v ∘ some) = v none)) :
    M.DefinableTerm f := hf

private theorem internal_pair_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Fin 2 → M.α => InternalPair M hM (v 0) (v 1)) := by
  apply M.definableTerm_of_graph
  have h : M.Definable (fun v : Option (Fin 2) → M.α => ∀ z,
      M.mem z (v none) ↔ z = v (some 0) ∨ z = v (some 1)) := by
    apply M.definable_forall_term
    exact M.definable_iff
      (M.definable_mem (Sum.inr ()) (Sum.inl none))
      (M.definable_or (M.definable_eq (Sum.inr ()) (Sum.inl (some 0)))
        (M.definable_eq (Sum.inr ()) (Sum.inl (some 1))))
  have heq (v : Option (Fin 2) → M.α) :
      InternalPair M hM (v (some 0)) (v (some 1)) = v none ↔
        ∀ z, M.mem z (v none) ↔ z = v (some 0) ∨ z = v (some 1) := by
    constructor
    · intro hv z
      rw [← hv]
      exact internal_pair_spec hM _ _ z
    · intro hv
      exact zermelo_extensionality hM (fun z => (internal_pair_spec hM _ _ z).trans (hv z).symm)
  simpa only [heq, Function.comp_apply] using h

private theorem internal_union_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Unit → M.α => InternalUnion M hM (v ())) := by
  apply M.definableTerm_of_graph
  have h : M.Definable (fun v : Option Unit → M.α => ∀ z,
      M.mem z (v none) ↔ ∃ y, M.mem y (v (some ())) ∧ M.mem z y) := by
    apply M.definable_forall_term
    apply M.definable_iff (M.definable_mem (Sum.inr ()) (Sum.inl none))
    apply M.definable_exists_term
    exact M.definable_and (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl (some ()))))
      (M.definable_mem (Sum.inl (Sum.inr ())) (Sum.inr ()))
  have heq (v : Option Unit → M.α) :
      InternalUnion M hM (v (some ())) = v none ↔
        ∀ z, M.mem z (v none) ↔ ∃ y, M.mem y (v (some ())) ∧ M.mem z y := by
    constructor
    · intro hv z
      rw [← hv]
      exact internal_union_spec hM _ z
    · intro hv
      exact zermelo_extensionality hM (fun z => (internal_union_spec hM _ z).trans (hv z).symm)
  simpa only [heq, Function.comp_apply] using h

private theorem internal_power_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Unit → M.α => InternalPower M hM (v ())) := by
  apply M.definableTerm_of_graph
  have h : M.Definable (fun v : Option Unit → M.α => ∀ z,
      M.mem z (v none) ↔ ∀ y, M.mem y z → M.mem y (v (some ()))) := by
    apply M.definable_forall_term
    apply M.definable_iff (M.definable_mem (Sum.inr ()) (Sum.inl none))
    apply M.definable_forall_term
    exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inr ())))
      (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl (some ()))))
  have heq (v : Option Unit → M.α) :
      InternalPower M hM (v (some ())) = v none ↔
        ∀ z, M.mem z (v none) ↔ ∀ y, M.mem y z → M.mem y (v (some ())) := by
    constructor
    · intro hv z
      rw [← hv]
      exact internal_power_spec hM _ z
    · intro hv
      exact zermelo_extensionality hM (fun z => (internal_power_spec hM _ z).trans (hv z).symm)
  simpa only [heq, Function.comp_apply] using h
private theorem zermelo_mem_irrefl {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : ¬M.mem x x := by
  have hp : UnaryDefinable M (fun x => ¬M.mem x x) :=
    M.definable_not (M.definable_mem () ())
  apply zermelo_induction hM hp _ x
  intro y ih hyy
  exact ih y hyy hyy

private def InternalSubset (M : MembershipStructure.{u}) (x y : M.α) : Prop :=
  ∀ z, M.mem z x → M.mem z y

private def InternalTransitive (M : MembershipStructure.{u}) (x : M.α) : Prop :=
  ∀ y, M.mem y x → InternalSubset M y x

private theorem internal_subset_definable (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    M.Definable (fun v => InternalSubset M (v i) (v j)) := by
  apply M.definable_forall_term
  exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl i))
    (M.definable_mem (Sum.inr ()) (Sum.inl j))

private theorem internal_transitive_definable (M : MembershipStructure.{u}) {α : Type} (i : α) :
    M.Definable (fun v => InternalTransitive M (v i)) := by
  apply M.definable_forall_term
  exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl i))
    (internal_subset_definable M (Sum.inr ()) (Sum.inl i))

private noncomputable def InternalBinaryUnion (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x y : M.α) : M.α :=
  InternalUnion M hM (InternalPair M hM x y)

private theorem internal_binary_union_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x y z : M.α) : M.mem z (InternalBinaryUnion M hM x y) ↔ M.mem z x ∨ M.mem z y := by
  rw [InternalBinaryUnion, internal_union_spec]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (internal_pair_spec hM x y w).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨x, (internal_pair_spec hM x y x).mpr (.inl rfl), hz⟩
    · exact ⟨y, (internal_pair_spec hM x y y).mpr (.inr rfl), hz⟩

private theorem internal_binary_union_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Fin 2 → M.α => InternalBinaryUnion M hM (v 0) (v 1)) := by
  exact M.term_comp (internal_union_definable M hM) (fun _ => internal_pair_definable M hM)

private theorem internal_subset_empty {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : InternalSubset M (InternalEmpty M hM) x := by
  intro y hy
  exact False.elim (internal_empty_spec hM y hy)

private theorem internal_transitive_union {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x y : M.α} (hx : InternalTransitive M x) (hy : InternalTransitive M y) :
    InternalTransitive M (InternalBinaryUnion M hM x y) := by
  intro z hz w hw
  rw [internal_binary_union_spec] at hz ⊢
  exact hz.elim (fun h => .inl (hx z h w hw)) (fun h => .inr (hy z h w hw))

private def InternalClosure (M : MembershipStructure.{u}) (x t : M.α) : Prop :=
  InternalTransitive M t ∧ M.mem x t ∧
    ∀ s, InternalTransitive M s → M.mem x s → InternalSubset M t s

private theorem internal_closure_definable (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    M.Definable (fun v => InternalClosure M (v i) (v j)) := by
  apply M.definable_and (internal_transitive_definable M j)
  apply M.definable_and (M.definable_mem i j)
  apply M.definable_forall_term
  apply M.definable_imp (internal_transitive_definable M (Sum.inr ()))
  exact M.definable_imp (M.definable_mem (Sum.inl i) (Sum.inr ()))
    (internal_subset_definable M (Sum.inl j) (Sum.inr ()))

private theorem internal_closure_unique {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x s t : M.α} (hs : InternalClosure M x s) (ht : InternalClosure M x t) : s = t :=
  zermelo_extensionality hM (fun z => ⟨hs.2.2 t ht.1 ht.2.1 z, ht.2.2 s hs.1 hs.2.1 z⟩)

private theorem internal_closure_exists {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : ∃ t, InternalClosure M x t := by
  have hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun x => ∃ t, InternalClosure M x t) := by
    apply M.definable_exists_term
    exact internal_closure_definable M (Sum.inl ()) (Sum.inr ())
  apply zermelo_induction hz hd _ x
  intro a ih
  have hrel : BinaryDefinable M (InternalClosure M) := internal_closure_definable M 0 1
  have huniq : ∀ y, M.mem y a → ∃! t, InternalClosure M y t := by
    intro y hy
    obtain ⟨t, ht⟩ := ih y hy
    exact ⟨t, ht, fun s hs => internal_closure_unique hz hs ht⟩
  obtain ⟨b, hb⟩ := zf_replace hM hrel a huniq
  let t := InternalBinaryUnion M hz (InternalPair M hz a a) (InternalUnion M hz b)
  have mem_t (z : M.α) : M.mem z t ↔ z = a ∨ ∃ y, M.mem y a ∧
      ∃ s, InternalClosure M y s ∧ M.mem z s := by
    dsimp [t]
    rw [internal_binary_union_spec, internal_pair_spec, internal_union_spec, or_self]
    constructor
    · rintro (rfl | ⟨s, hs, hzs⟩)
      · exact Or.inl rfl
      · obtain ⟨y, hy, hcl⟩ := (hb s).mp hs
        exact Or.inr ⟨y, hy, s, hcl, hzs⟩
    · rintro (rfl | ⟨y, hy, s, hcl, hzs⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, (hb s).mpr ⟨y, hy, hcl⟩, hzs⟩
  refine ⟨t, ?_, (mem_t a).mpr (.inl rfl), ?_⟩
  · intro z hz w hw
    rcases (mem_t z).mp hz with rfl | ⟨y, hy, s, hcl, hzs⟩
    · obtain ⟨s, hcl⟩ := ih w hw
      exact (mem_t w).mpr (.inr ⟨w, hw, s, hcl, hcl.2.1⟩)
    · exact (mem_t w).mpr (.inr ⟨y, hy, s, hcl, hcl.1 z hzs w hw⟩)
  · intro s hs has z hz
    rcases (mem_t z).mp hz with rfl | ⟨y, hy, t', hcl, hzt⟩
    · exact has
    · exact hcl.2.2 s hs (hs a has y hy) z hzt

private noncomputable def InternalTC (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (x : M.α) : M.α := (internal_closure_exists hM x).choose

private theorem internal_tc_spec {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : InternalClosure M x (InternalTC M hM x) :=
  (internal_closure_exists hM x).choose_spec

private theorem internal_tc_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    M.DefinableTerm (fun v : Unit → M.α => InternalTC M hM (v ())) := by
  apply M.definableTerm_of_graph
  have h := internal_closure_definable M (some ()) none
  have heq (v : Option Unit → M.α) :
      InternalTC M hM (v (some ())) = v none ↔ InternalClosure M (v (some ())) (v none) := by
    constructor
    · intro hv
      rw [← hv]
      exact internal_tc_spec hM _
    · intro hv
      exact internal_closure_unique (model_zermelo_of_zf hM) (internal_tc_spec hM _) hv
  simpa only [heq, Function.comp_apply] using h

private theorem internal_tc_of_mem {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : M.mem x y) :
    InternalSubset M (InternalTC M hM x) (InternalTC M hM y) := by
  have hx := internal_tc_spec hM x
  have hy := internal_tc_spec hM y
  exact hx.2.2 _ hy.1 (hy.1 y hy.2.1 x hxy)

private theorem internal_tc_contains {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : M.mem x (InternalTC M hM x) :=
  (internal_tc_spec hM x).2.1

private noncomputable def InternalOrderedPair (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x y : M.α) : M.α :=
  InternalPair M hM (InternalPair M hM x x) (InternalPair M hM x y)

private theorem internal_ordered_pair_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Fin 2 → M.α => InternalOrderedPair M hM (v 0) (v 1)) := by
  apply M.term_comp (g := fun v => ![InternalPair M hM (v 0) (v 0), InternalPair M hM (v 0) (v 1)])
    (internal_pair_definable M hM)
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
  · exact M.term_comp (g := fun v _ => v 0) (internal_pair_definable M hM) (fun _ => M.term_var 0)
  · exact internal_pair_definable M hM

private theorem internal_singleton_inj {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x y : M.α} (h : InternalPair M hM x x = InternalPair M hM y y) : x = y := by
  have hx := (internal_pair_spec hM x x x).mpr (.inl rfl)
  rw [h, internal_pair_spec] at hx
  exact hx.elim id id

private theorem internal_pair_eq_singleton {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x y z : M.α} (h : InternalPair M hM x y = InternalPair M hM z z) :
    x = z ∧ y = z := by
  have hx := (internal_pair_spec hM x y x).mpr (.inl rfl)
  have hy := (internal_pair_spec hM x y y).mpr (.inr rfl)
  rw [h, internal_pair_spec] at hx hy
  exact ⟨hx.elim id id, hy.elim id id⟩

private theorem internal_ordered_pair_inj {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x y z w : M.α} (h : InternalOrderedPair M hM x y = InternalOrderedPair M hM z w) :
    x = z ∧ y = w := by
  have h1 := (internal_pair_spec hM (InternalPair M hM x x) (InternalPair M hM x y)
    (InternalPair M hM x x)).mpr (.inl rfl)
  change M.mem (InternalPair M hM x x) (InternalOrderedPair M hM x y) at h1
  rw [h] at h1
  change M.mem (InternalPair M hM x x)
    (InternalPair M hM (InternalPair M hM z z) (InternalPair M hM z w)) at h1
  have hxz : x = z := by
    rcases (internal_pair_spec hM _ _ _).mp h1 with h1 | h1
    · exact internal_singleton_inj hM h1
    · exact (internal_pair_eq_singleton hM h1.symm).1.symm
  subst z
  refine ⟨rfl, ?_⟩
  have h2 := (internal_pair_spec hM (InternalPair M hM x x) (InternalPair M hM x y)
    (InternalPair M hM x y)).mpr (.inr rfl)
  change M.mem (InternalPair M hM x y) (InternalOrderedPair M hM x y) at h2
  rw [h] at h2
  change M.mem (InternalPair M hM x y)
    (InternalPair M hM (InternalPair M hM x x) (InternalPair M hM x w)) at h2
  rcases (internal_pair_spec hM _ _ _).mp h2 with h2 | h2
  · have hyx := (internal_pair_eq_singleton hM h2).2
    subst y
    have h3 := (internal_pair_spec hM (InternalPair M hM x x) (InternalPair M hM x w)
      (InternalPair M hM x w)).mpr (.inr rfl)
    change M.mem (InternalPair M hM x w) (InternalOrderedPair M hM x w) at h3
    rw [← h] at h3
    change M.mem (InternalPair M hM x w)
      (InternalPair M hM (InternalPair M hM x x) (InternalPair M hM x x)) at h3
    have hs := ((internal_pair_spec hM _ _ _).mp h3).elim id id
    exact (internal_pair_eq_singleton hM hs).2.symm
  · have hy := (internal_pair_spec hM x y y).mpr (.inr rfl)
    rw [h2, internal_pair_spec] at hy
    rcases hy with rfl | hy
    · have hw := (internal_pair_spec hM y w w).mpr (.inr rfl)
      rw [← h2, internal_pair_spec] at hw
      exact (hw.elim id id).symm
    · exact hy

private def InternalGraphValue (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (f x y : M.α) : Prop := M.mem (InternalOrderedPair M hM x y) f

private theorem internal_graph_value_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j k : α) :
    M.Definable (fun v => InternalGraphValue M hM (v i) (v j) (v k)) := by
  apply M.term_mem _ (M.term_var i)
  apply M.term_comp (g := fun v => ![v j, v k]) (internal_ordered_pair_definable M hM)
  intro l
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun r => Fin.elim0 r) l) l
  · exact M.term_var j
  · exact M.term_var k

private def InternalFunction (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (f d : M.α) : Prop :=
  (∀ x, M.mem x d → ∃ y, InternalGraphValue M hM f x y ∧
    ∀ z, InternalGraphValue M hM f x z → z = y) ∧
  (∀ p, M.mem p f → ∃ x y, M.mem x d ∧ p = InternalOrderedPair M hM x y)

private theorem internal_function_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j : α) :
    M.Definable (fun v => InternalFunction M hM (v i) (v j)) := by
  apply M.definable_and
  · apply M.definable_forall_term
    apply M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl j))
    apply M.definable_exists_term
    apply M.definable_and
      (internal_graph_value_definable M hM (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    apply M.definable_forall_term
    exact M.definable_imp
      (internal_graph_value_definable M hM (Sum.inl (Sum.inl (Sum.inl i)))
        (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
      (M.definable_eq (Sum.inr ()) (Sum.inl (Sum.inr ())))
  · apply M.definable_forall_term
    apply M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl i))
    apply M.definable_exists_term
    apply M.definable_exists_term
    apply M.definable_and (M.definable_mem (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl j))))
    apply M.term_eq (M.term_var (Sum.inl (Sum.inl (Sum.inr ()))))
    apply M.term_comp (g := fun v => ![v (Sum.inl (Sum.inr ())), v (Sum.inr ())])
      (internal_ordered_pair_definable M hM)
    intro l
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun r => Fin.elim0 r) l) l
    · exact M.term_var (Sum.inl (Sum.inr ()))
    · exact M.term_var (Sum.inr ())
private theorem zf_image {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {f : M.α → M.α}
    (hf : M.DefinableTerm (fun v : Unit → M.α => f (v ()))) (x : M.α) :
    ∃ y, ∀ z, M.mem z y ↔ ∃ w, M.mem w x ∧ f w = z := by
  have hd : BinaryDefinable M (fun w z => f w = z) := by
    apply M.term_eq _ (M.term_var 1)
    exact M.term_comp (g := fun v _ => v 0) hf (fun _ => M.term_var 0)
  exact zf_replace hM hd x (fun w _ => ⟨f w, rfl, fun z h => h.symm⟩)

private theorem zf_graph {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {f : M.α → M.α}
    (hf : M.DefinableTerm (fun v : Unit → M.α => f (v ()))) (x : M.α) :
    ∃ g, ∀ p, M.mem p g ↔ ∃ y, M.mem y x ∧
      p = InternalOrderedPair M (model_zermelo_of_zf hM) y (f y) := by
  let hz := model_zermelo_of_zf hM
  have hd : M.DefinableTerm (fun v : Unit → M.α =>
      InternalOrderedPair M hz (v ()) (f (v ()))) := by
    apply M.term_comp (g := fun v => ![v (), f (v ())]) (internal_ordered_pair_definable M hz)
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
    · exact M.term_var ()
    · exact hf
  obtain ⟨g, hg⟩ := zf_image hM (f := fun y => InternalOrderedPair M hz y (f y)) hd x
  exact ⟨g, fun p => (hg p).trans (by
    apply exists_congr
    intro y
    exact and_congr_right fun _ => eq_comm)⟩

private theorem internal_function_value_unique {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {f d x y z : M.α} (hf : InternalFunction M hM f d)
    (hxy : InternalGraphValue M hM f x y) (hxz : InternalGraphValue M hM f x z) : y = z := by
  obtain ⟨x', y', hx', hp⟩ := hf.2 _ hxy
  obtain ⟨rfl, rfl⟩ := internal_ordered_pair_inj hM hp
  obtain ⟨w, _, hw⟩ := hf.1 x hx'
  exact (hw y hxy).trans (hw z hxz).symm

private theorem internal_function_domain {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {f d x y : M.α} (hf : InternalFunction M hM f d)
    (hxy : InternalGraphValue M hM f x y) : M.mem x d := by
  obtain ⟨x', y', hx', hp⟩ := hf.2 _ hxy
  obtain ⟨rfl, rfl⟩ := internal_ordered_pair_inj hM hp
  exact hx'

private theorem internal_function_ext {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {f g d : M.α} (hf : InternalFunction M hM f d) (hg : InternalFunction M hM g d)
    (hfg : ∀ x y z, M.mem x d → InternalGraphValue M hM f x y →
      InternalGraphValue M hM g x z → y = z) : f = g := by
  apply zermelo_extensionality hM
  intro p
  constructor
  · intro hp
    obtain ⟨x, y, hx, rfl⟩ := hf.2 p hp
    obtain ⟨z, hz, _⟩ := hg.1 x hx
    have he := hfg x y z hx hp hz
    exact he ▸ hz
  · intro hp
    obtain ⟨x, z, hx, rfl⟩ := hg.2 p hp
    obtain ⟨y, hy, _⟩ := hf.1 x hx
    have he := hfg x y z hx hy hp
    exact he ▸ hy

private theorem internal_tc_unfold {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x z : M.α) :
    M.mem z (InternalTC M hM x) ↔ z = x ∨ ∃ y, M.mem y x ∧ M.mem z (InternalTC M hM y) := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨b, hb⟩ := zf_image hM (f := InternalTC M hM) (internal_tc_definable M hM) x
  let t := InternalBinaryUnion M hz (InternalPair M hz x x) (InternalUnion M hz b)
  have ht (w : M.α) : M.mem w t ↔ w = x ∨ ∃ y, M.mem y x ∧ M.mem w (InternalTC M hM y) := by
    dsimp [t]
    rw [internal_binary_union_spec, internal_pair_spec, internal_union_spec, or_self]
    constructor
    · rintro (he | ⟨s, hs, hws⟩)
      · exact .inl he
      · obtain ⟨y, hy, rfl⟩ := (hb s).mp hs
        exact .inr ⟨y, hy, hws⟩
    · rintro (he | ⟨y, hy, hwy⟩)
      · exact .inl he
      · exact .inr ⟨_, (hb _).mpr ⟨y, hy, rfl⟩, hwy⟩
  have hc : InternalClosure M x t := by
    refine ⟨?_, (ht x).mpr (.inl rfl), ?_⟩
    · intro y hy w hw
      rcases (ht y).mp hy with rfl | ⟨v, hv, hyv⟩
      · exact (ht w).mpr (.inr ⟨w, hw, internal_tc_contains hM w⟩)
      · exact (ht w).mpr (.inr ⟨v, hv, (internal_tc_spec hM v).1 y hyv w hw⟩)
    · intro s hs hxs w hw
      rcases (ht w).mp hw with rfl | ⟨v, hv, hwv⟩
      · exact hxs
      · exact (internal_tc_spec hM v).2.2 s hs (hs x hxs v hv) w hwv
  have he := internal_closure_unique hz (internal_tc_spec hM x) hc
  rw [he]
  exact ht z

private theorem internal_tc_mem_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    {α : Type} (i j : α) :
    M.Definable (fun v => M.mem (v i) (InternalTC M hM (v j))) := by
  apply M.term_mem (M.term_var i)
  exact M.term_comp (g := fun v _ => v j) (internal_tc_definable M hM) (fun _ => M.term_var j)

private theorem internal_not_self_below_tc {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : ¬M.mem x (InternalUnion M (model_zermelo_of_zf hM) (InternalTC M hM x)) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun x => ¬M.mem x (InternalUnion M hz (InternalTC M hM x))) := by
    apply M.definable_not
    apply M.term_mem (M.term_var ())
    exact M.term_comp (g := fun v _ => InternalTC M hM (v ())) (internal_union_definable M hz)
      (fun _ => internal_tc_definable M hM)
  apply zermelo_induction hz hd _ x
  intro a ih ha
  obtain ⟨z, hzt, haz⟩ := (internal_union_spec hz (InternalTC M hM a) a).mp ha
  rcases (internal_tc_unfold hM a z).mp hzt with rfl | ⟨y, hy, hzy⟩
  · exact zermelo_mem_irrefl (model_zermelo_of_zf hM) _ haz
  · have hay := (internal_tc_spec hM y).1 z hzy a haz
    have hyy : M.mem y (InternalUnion M (model_zermelo_of_zf hM) (InternalTC M hM y)) :=
      (internal_union_spec (model_zermelo_of_zf hM) _ _).mpr ⟨a, hay, hy⟩
    exact ih y hy hyy

private theorem internal_tc_no_above {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : M.mem x y) : ¬M.mem y (InternalTC M hM x) := by
  intro hy
  exact internal_not_self_below_tc hM x
    ((internal_union_spec (model_zermelo_of_zf hM) _ _).mpr ⟨y, hy, hxy⟩)

private theorem internal_tc_mono {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : M.mem x (InternalTC M hM y)) :
    InternalSubset M (InternalTC M hM x) (InternalTC M hM y) :=
  (internal_tc_spec hM x).2.2 _ (internal_tc_spec hM y).1 hxy

private def InternalThin (M : MembershipStructure.{u}) (x : M.α) : Prop :=
  ∀ y z, M.mem y x → M.mem z x → y = z

private def InternalChain (M : MembershipStructure.{u}) (x : M.α) : Prop :=
  ∃ t, InternalTransitive M t ∧ M.mem x t ∧ ∀ y, M.mem y t → InternalThin M y

private theorem internal_thin_definable (M : MembershipStructure.{u}) {α : Type} (i : α) :
    M.Definable (fun v => InternalThin M (v i)) := by
  apply M.definable_forall_term
  apply M.definable_forall_term
  exact M.definable_imp (M.definable_mem (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl i)))
    (M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl i)))
      (M.definable_eq (Sum.inl (Sum.inr ())) (Sum.inr ())))

private theorem internal_chain_definable (M : MembershipStructure.{u}) {α : Type} (i : α) :
    M.Definable (fun v => InternalChain M (v i)) := by
  apply M.definable_exists_term
  apply M.definable_and (internal_transitive_definable M (Sum.inr ()))
  apply M.definable_and (M.definable_mem (Sum.inl i) (Sum.inr ()))
  apply M.definable_forall_term
  exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inr ())))
    (internal_thin_definable M (Sum.inr ()))

private theorem internal_chain_thin {M : MembershipStructure.{u}} {x : M.α}
    (hx : InternalChain M x) : InternalThin M x := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  exact hh x hxt

private theorem internal_chain_mem {M : MembershipStructure.{u}} {x y : M.α}
    (hx : InternalChain M x) (hy : M.mem y x) : InternalChain M y := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  exact ⟨t, ht, ht x hxt y hy, hh⟩

private theorem internal_chain_tc {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hx : InternalChain M x) (hy : M.mem y (InternalTC M hM x)) :
    InternalChain M y := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  have hyt := (internal_tc_spec hM x).2.2 t ht hxt y hy
  exact ⟨t, ht, hyt, hh⟩

private theorem internal_chain_singleton {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x : M.α} (hx : InternalChain M x) : InternalChain M (InternalPair M hM x x) := by
  obtain ⟨t, ht, hxt, hh⟩ := hx
  let s := InternalPair M hM x x
  let u := InternalBinaryUnion M hM t (InternalPair M hM s s)
  have hu (z : M.α) : M.mem z u ↔ M.mem z t ∨ z = s := by
    dsimp [u]
    rw [internal_binary_union_spec, internal_pair_spec, or_self]
  refine ⟨u, ?_, (hu s).mpr (.inr rfl), ?_⟩
  · intro z hz w hw
    rcases (hu z).mp hz with hzt | rfl
    · exact (hu w).mpr (.inl (ht z hzt w hw))
    · have he : w = x := ((internal_pair_spec hM x x w).mp hw).elim id id
      exact (hu w).mpr (.inl (he ▸ hxt))
  · intro z hz
    rcases (hu z).mp hz with hzt | rfl
    · exact hh z hzt
    · intro y z hy hz
      have hyx := ((internal_pair_spec hM x x y).mp hy).elim id id
      have hzx := ((internal_pair_spec hM x x z).mp hz).elim id id
      exact hyx.trans hzx.symm
private def InternalImage (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (f x b : M.α) : Prop :=
  ∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ InternalGraphValue M hM f y z

private theorem internal_image_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j k : α) : M.Definable (fun v => InternalImage M hM (v i) (v j) (v k)) := by
  apply M.definable_forall_term
  apply M.definable_iff (M.definable_mem (Sum.inr ()) (Sum.inl k))
  apply M.definable_exists_term
  exact M.definable_and (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl j)))
    (internal_graph_value_definable M hM (Sum.inl (Sum.inl i)) (Sum.inr ()) (Sum.inl (Sum.inr ())))

private def InternalRecursionGraph (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (F : M.α → M.α → M.α) (f d : M.α) : Prop :=
  InternalTransitive M d ∧ InternalFunction M hM f d ∧
    ∀ x y, M.mem x d → InternalGraphValue M hM f x y →
      ∃ b, InternalImage M hM f x b ∧ y = F x b

private theorem internal_recursion_graph_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1)))
    {α : Type} (i j : α) :
    M.Definable (fun v => InternalRecursionGraph M hM F (v i) (v j)) := by
  apply M.definable_and (internal_transitive_definable M j)
  apply M.definable_and (internal_function_definable M hM i j)
  apply M.definable_forall_term
  apply M.definable_forall_term
  apply M.definable_imp (M.definable_mem (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl j)))
  apply M.definable_imp (internal_graph_value_definable M hM
    (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  apply M.definable_exists_term
  apply M.definable_and (internal_image_definable M hM
    (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
  apply M.term_eq (M.term_var (Sum.inl (Sum.inr ())))
  apply M.term_comp (g := fun v => ![v (Sum.inl (Sum.inl (Sum.inr ()))), v (Sum.inr ())]) hF
  intro l
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun r => Fin.elim0 r) l) l
  · exact M.term_var (Sum.inl (Sum.inl (Sum.inr ())))
  · exact M.term_var (Sum.inr ())

private theorem internal_recursion_coherent {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {F : M.α → M.α → M.α} {f d g e : M.α}
    (hf : InternalRecursionGraph M hM F f d) (hg : InternalRecursionGraph M hM F g e) :
    ∀ x y z, M.mem x d → M.mem x e → InternalGraphValue M hM f x y →
      InternalGraphValue M hM g x z → y = z := by
  have hd : UnaryDefinable M (fun x => ∀ y z, M.mem x d → M.mem x e →
      InternalGraphValue M hM f x y → InternalGraphValue M hM g x z → y = z) := by
    apply M.definable_forall_term
    apply M.definable_forall_term
    apply M.definable_imp (M.term_mem (M.term_var (Sum.inl (Sum.inl ()))) (M.term_param d))
    apply M.definable_imp (M.term_mem (M.term_var (Sum.inl (Sum.inl ()))) (M.term_param e))
    have hfv : M.Definable (fun v : ((Unit ⊕ Unit) ⊕ Unit) → M.α =>
        InternalGraphValue M hM f (v (.inl (.inl ()))) (v (.inl (.inr ())))) := by
      apply M.term_mem _ (M.term_param f)
      apply M.term_comp (g := fun v => ![v (Sum.inl (Sum.inl ())), v (Sum.inl (Sum.inr ()))])
        (internal_ordered_pair_definable M hM)
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · exact M.term_var (Sum.inl (Sum.inl ()))
      · exact M.term_var (Sum.inl (Sum.inr ()))
    have hgv : M.Definable (fun v : ((Unit ⊕ Unit) ⊕ Unit) → M.α =>
        InternalGraphValue M hM g (v (.inl (.inl ()))) (v (.inr ()))) := by
      apply M.term_mem _ (M.term_param g)
      apply M.term_comp (g := fun v => ![v (Sum.inl (Sum.inl ())), v (Sum.inr ())])
        (internal_ordered_pair_definable M hM)
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
      · exact M.term_var (Sum.inl (Sum.inl ()))
      · exact M.term_var (Sum.inr ())
    exact M.definable_imp hfv (M.definable_imp hgv
      (M.definable_eq (Sum.inl (Sum.inr ())) (Sum.inr ())))
  apply zermelo_induction hM hd
  intro x ih y z hxd hxe hfy hgz
  obtain ⟨b, hb, rfl⟩ := hf.2.2 x y hxd hfy
  obtain ⟨c, hc, rfl⟩ := hg.2.2 x z hxe hgz
  congr 1
  apply zermelo_extensionality hM
  intro w
  rw [hb w, hc w]
  constructor
  · rintro ⟨v, hvx, hvw⟩
    obtain ⟨z, hvz, _⟩ := hg.2.1.1 v (hg.1 x hxe v hvx)
    have he := ih v hvx w z (hf.1 x hxd v hvx) (hg.1 x hxe v hvx) hvw hvz
    exact ⟨v, hvx, he ▸ hvz⟩
  · rintro ⟨v, hvx, hvw⟩
    obtain ⟨y, hvy, _⟩ := hf.2.1.1 v (hf.1 x hxd v hvx)
    have he := ih v hvx y w (hf.1 x hxd v hvx) (hg.1 x hxe v hvx) hvy hvw
    exact ⟨v, hvx, he ▸ hvy⟩

private theorem internal_recursion_unique {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {F : M.α → M.α → M.α} {f g d : M.α}
    (hf : InternalRecursionGraph M hM F f d) (hg : InternalRecursionGraph M hM F g d) : f = g :=
  internal_function_ext hM hf.2.1 hg.2.1 (fun x y z hx =>
    internal_recursion_coherent hM hf hg x y z hx hx)

private theorem internal_recursion_exists {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) (a : M.α) :
    ∃ f, InternalRecursionGraph M (model_zermelo_of_zf hM) F f (InternalTC M hM a) := by
  let hz := model_zermelo_of_zf hM
  have hd {α : Type} (i j : α) : M.Definable (fun v =>
      InternalRecursionGraph M hz F (v j) (InternalTC M hM (v i))) := by
    apply M.definable_preimage (f := fun v => ![v j, InternalTC M hM (v i)])
      (internal_recursion_graph_definable M hz F hF (0 : Fin 2) 1)
    intro k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => Fin.elim0 l) k) k
    · exact M.term_var j
    · exact M.term_comp (g := fun v _ => v i) (internal_tc_definable M hM) (fun _ => M.term_var i)
  have hp : UnaryDefinable M (fun x => ∃ f, InternalRecursionGraph M hz F f (InternalTC M hM x)) := by
    apply M.definable_exists_term
    exact hd (Sum.inl ()) (Sum.inr ())
  apply zermelo_induction hz hp _ a
  intro x ih
  have hu : ∀ y, M.mem y x → ∃! f, InternalRecursionGraph M hz F f (InternalTC M hM y) := by
    intro y hy
    obtain ⟨f, hf⟩ := ih y hy
    exact ⟨f, hf, fun g hg => internal_recursion_unique hz hg hf⟩
  obtain ⟨B, hB⟩ := zf_replace hM (p := fun y f =>
    InternalRecursionGraph M hz F f (InternalTC M hM y)) (hd 0 1) x hu
  let g := InternalUnion M hz B
  have gmem (p : M.α) : M.mem p g ↔ ∃ y, M.mem y x ∧
      ∃ f, InternalRecursionGraph M hz F f (InternalTC M hM y) ∧ M.mem p f := by
    dsimp [g]
    rw [internal_union_spec]
    constructor
    · rintro ⟨f, hf, hpf⟩
      obtain ⟨y, hy, hf⟩ := (hB f).mp hf
      exact ⟨y, hy, f, hf, hpf⟩
    · rintro ⟨y, hy, f, hf, hpf⟩
      exact ⟨f, (hB f).mpr ⟨y, hy, hf⟩, hpf⟩
  have gdom {v w : M.α} (hvw : InternalGraphValue M hz g v w) :
      v ≠ x ∧ M.mem v (InternalTC M hM x) := by
    obtain ⟨y, hy, f, hf, hvf⟩ := (gmem _).mp hvw
    have hv := internal_function_domain hz hf.2.1 hvf
    exact ⟨fun he => internal_tc_no_above hM hy (he ▸ hv),
      internal_tc_of_mem hM hy v hv⟩
  have gtotal {v : M.α} (hv : M.mem v (InternalTC M hM x)) (hvx : v ≠ x) :
      ∃ w, InternalGraphValue M hz g v w := by
    obtain he | ⟨y, hy, hvy⟩ := (internal_tc_unfold hM x v).mp hv
    · exact False.elim (hvx he)
    · obtain ⟨f, hf⟩ := ih y hy
      obtain ⟨w, hw, _⟩ := hf.2.1.1 v hvy
      exact ⟨w, (gmem _).mpr ⟨y, hy, f, hf, hw⟩⟩
  have guniq {v w z : M.α} (hw : InternalGraphValue M hz g v w)
      (hz' : InternalGraphValue M hz g v z) : w = z := by
    obtain ⟨y, hy, f, hf, hvf⟩ := (gmem _).mp hw
    obtain ⟨y', hy', f', hf', hvf'⟩ := (gmem _).mp hz'
    exact internal_recursion_coherent hz hf hf' v w z
      (internal_function_domain hz hf.2.1 hvf) (internal_function_domain hz hf'.2.1 hvf') hvf hvf'
  have hgdef : BinaryDefinable M (InternalGraphValue M hz g) := by
    apply M.term_mem _ (M.term_param g)
    exact internal_ordered_pair_definable M hz
  have gx : ∀ y, M.mem y x → ∃! w, InternalGraphValue M hz g y w := by
    intro y hy
    obtain ⟨w, hw⟩ := gtotal ((internal_tc_spec hM x).1 x (internal_tc_contains hM x) y hy)
      (fun he => zermelo_mem_irrefl hz x (he ▸ hy))
    exact ⟨w, hw, fun z hz' => guniq hz' hw⟩
  obtain ⟨b, hb⟩ := zf_replace hM hgdef x gx
  let r := F x b
  let f := InternalBinaryUnion M hz g
    (InternalPair M hz (InternalOrderedPair M hz x r) (InternalOrderedPair M hz x r))
  have fmem (p : M.α) : M.mem p f ↔ M.mem p g ∨ p = InternalOrderedPair M hz x r := by
    dsimp [f]
    rw [internal_binary_union_spec, internal_pair_spec, or_self]
  have fval (v w : M.α) : InternalGraphValue M hz f v w ↔
      InternalGraphValue M hz g v w ∨ (v = x ∧ w = r) := by
    rw [InternalGraphValue, fmem]
    exact or_congr Iff.rfl ⟨internal_ordered_pair_inj hz,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have ffun : InternalFunction M hz f (InternalTC M hM x) := by
    constructor
    · intro v hv
      by_cases hvx : v = x
      · subst v
        refine ⟨r, (fval x r).mpr (.inr ⟨rfl, rfl⟩), ?_⟩
        intro w hw
        rcases (fval x w).mp hw with hg | ⟨_, he⟩
        · exact False.elim ((gdom hg).1 rfl)
        · exact he
      · obtain ⟨w, hw⟩ := gtotal hv hvx
        refine ⟨w, (fval v w).mpr (.inl hw), ?_⟩
        intro z hz'
        rcases (fval v z).mp hz' with hg | ⟨he, _⟩
        · exact guniq hg hw
        · exact False.elim (hvx he)
    · intro p hp
      rcases (fmem p).mp hp with hg | rfl
      · obtain ⟨y, hy, q, hq, hpq⟩ := (gmem p).mp hg
        obtain ⟨v, w, hv, rfl⟩ := hq.2.1.2 p hpq
        exact ⟨v, w, internal_tc_of_mem hM hy v hv, rfl⟩
      · exact ⟨x, r, internal_tc_contains hM x, rfl⟩
  refine ⟨f, (internal_tc_spec hM x).1, ffun, ?_⟩
  intro v w hv hw
  by_cases hvx : v = x
  · subst v
    have hwr : w = r := internal_function_value_unique hz ffun hw
      ((fval x r).mpr (.inr ⟨rfl, rfl⟩))
    refine ⟨b, ?_, hwr⟩
    intro z
    rw [hb z]
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    constructor
    · exact fun hg => (fval y z).mpr (.inl hg)
    · intro hf'
      rcases (fval y z).mp hf' with hg | ⟨he, _⟩
      · exact hg
      · exact False.elim (zermelo_mem_irrefl hz x (he ▸ hy))
  · have hgw : InternalGraphValue M hz g v w :=
      ((fval v w).mp hw).resolve_right (fun h => hvx h.1)
    obtain ⟨y, hy, q, hq, hvq⟩ := (gmem _).mp hgw
    have hvy := internal_function_domain hz hq.2.1 hvq
    obtain ⟨c, hc, hcw⟩ := hq.2.2 v w hvy hvq
    refine ⟨c, ?_, hcw⟩
    intro z
    rw [hc z]
    apply exists_congr
    intro t
    apply and_congr_right
    intro htv
    constructor
    · intro hqt
      exact (fval t z).mpr (.inl ((gmem _).mpr ⟨y, hy, q, hq, hqt⟩))
    · intro hft
      have htx : t ≠ x := by
        intro he
        exact internal_not_self_below_tc hM x
          ((internal_union_spec hz _ _).mpr ⟨v, hv, he ▸ htv⟩)
      have hgt := ((fval t z).mp hft).resolve_right (fun h => htx h.1)
      obtain ⟨w', hw', _⟩ := hq.2.1.1 t (hq.1 v hvy t htv)
      have hg' : InternalGraphValue M hz g t w' := (gmem _).mpr ⟨y, hy, q, hq, hw'⟩
      have he := guniq hgt hg'
      exact he ▸ hw'

private def InternalRecursiveValue (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (F : M.α → M.α → M.α) (x y : M.α) : Prop :=
  ∃ f d, InternalRecursionGraph M hM F f d ∧ M.mem x d ∧ InternalGraphValue M hM f x y

private theorem internal_recursive_value_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1)))
    {α : Type} (i j : α) : M.Definable (fun v => InternalRecursiveValue M hM F (v i) (v j)) := by
  apply M.definable_exists_term
  apply M.definable_exists_term
  apply M.definable_and
    (internal_recursion_graph_definable M hM F hF (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact M.definable_and (M.definable_mem (Sum.inl (Sum.inl i)) (Sum.inr ()))
    (internal_graph_value_definable M hM (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl i))
      (Sum.inl (Sum.inl j)))

private theorem internal_recursive_value_unique {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {F : M.α → M.α → M.α} {x y z : M.α}
    (hy : InternalRecursiveValue M hM F x y) (hz : InternalRecursiveValue M hM F x z) : y = z := by
  obtain ⟨f, d, hf, hxd, hy⟩ := hy
  obtain ⟨g, e, hg, hxe, hz⟩ := hz
  exact internal_recursion_coherent hM hf hg x y z hxd hxe hy hz

private theorem internal_recursive_value_exists {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) (x : M.α) :
    ∃ y, InternalRecursiveValue M (model_zermelo_of_zf hM) F x y := by
  obtain ⟨f, hf⟩ := internal_recursion_exists hM F hF x
  obtain ⟨y, hy, _⟩ := hf.2.1.1 x (internal_tc_contains hM x)
  exact ⟨y, f, InternalTC M hM x, hf, internal_tc_contains hM x, hy⟩

private noncomputable def InternalRecursor (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) (x : M.α) : M.α :=
  (internal_recursive_value_exists hM F hF x).choose

private theorem internal_recursor_spec {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) (x : M.α) :
    InternalRecursiveValue M (model_zermelo_of_zf hM) F x (InternalRecursor M hM F hF x) :=
  (internal_recursive_value_exists hM F hF x).choose_spec

private theorem internal_recursor_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) :
    M.DefinableTerm (fun v : Unit → M.α => InternalRecursor M hM F hF (v ())) := by
  apply M.definableTerm_of_graph
  have hd := internal_recursive_value_definable M (model_zermelo_of_zf hM) F hF (some ()) none
  have he (v : Option Unit → M.α) : InternalRecursor M hM F hF (v (some ())) = v none ↔
      InternalRecursiveValue M (model_zermelo_of_zf hM) F (v (some ())) (v none) := by
    constructor
    · intro hv
      rw [← hv]
      exact internal_recursor_spec hM F hF _
    · exact fun h => internal_recursive_value_unique (model_zermelo_of_zf hM)
        (internal_recursor_spec hM F hF _) h
  simpa only [he, Function.comp_apply] using hd

private theorem internal_recursor_eq {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (F : M.α → M.α → M.α)
    (hF : M.DefinableTerm (fun v : Fin 2 → M.α => F (v 0) (v 1))) (x : M.α) :
    ∃ b, (∀ z, M.mem z b ↔ ∃ y, M.mem y x ∧ InternalRecursor M hM F hF y = z) ∧
      InternalRecursor M hM F hF x = F x b := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨f, d, hf, hxd, hx⟩ := internal_recursor_spec hM F hF x
  obtain ⟨b, hb, he⟩ := hf.2.2 x _ hxd hx
  refine ⟨b, ?_, he⟩
  intro z
  rw [hb z]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  constructor
  · intro hyz
    exact internal_recursive_value_unique hz (internal_recursor_spec hM F hF y)
      ⟨f, d, hf, hf.1 x hxd y hy, hyz⟩
  · intro hyz
    obtain ⟨w, hw, _⟩ := hf.2.1.1 y (hf.1 x hxd y hy)
    have hwz := internal_recursive_value_unique hz
      ⟨f, d, hf, hf.1 x hxd y hy, hw⟩ (internal_recursor_spec hM F hF y)
    exact hwz.trans hyz ▸ hw

private noncomputable def RankStep (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (_x b : M.α) : M.α := InternalPower M hM (InternalUnion M hM b)

private theorem rank_step_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Fin 2 → M.α => RankStep M hM (v 0) (v 1)) := by
  apply M.term_comp (g := fun v _ => InternalUnion M hM (v 1)) (internal_power_definable M hM)
  intro _
  exact M.term_comp (g := fun v _ => v 1) (internal_union_definable M hM) (fun _ => M.term_var 1)

private noncomputable def InternalHierarchy (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (x : M.α) : M.α :=
  InternalRecursor M hM (RankStep M (model_zermelo_of_zf hM))
    (rank_step_definable M (model_zermelo_of_zf hM)) x

private theorem internal_hierarchy_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    M.DefinableTerm (fun v : Unit → M.α => InternalHierarchy M hM (v ())) :=
  internal_recursor_definable M hM _ _

private theorem internal_hierarchy_mem {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x z : M.α) :
    M.mem z (InternalHierarchy M hM x) ↔
      ∀ w, M.mem w z → ∃ y, M.mem y x ∧ M.mem w (InternalHierarchy M hM y) := by
  obtain ⟨b, hb, he⟩ := internal_recursor_eq hM (RankStep M (model_zermelo_of_zf hM))
    (rank_step_definable M (model_zermelo_of_zf hM)) x
  change InternalHierarchy M hM x = InternalPower M (model_zermelo_of_zf hM)
    (InternalUnion M (model_zermelo_of_zf hM) b) at he
  rw [he, internal_power_spec]
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro _
  rw [internal_union_spec]
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨y, hy, rfl⟩ := (hb v).mp hv
    exact ⟨y, hy, hw⟩
  · rintro ⟨y, hy, hw⟩
    exact ⟨InternalHierarchy M hM y, (hb _).mpr ⟨y, hy, rfl⟩, hw⟩

private theorem internal_hierarchy_empty {M : MembershipStructure.{u}} (hM : M.Models zfTheory) :
    InternalHierarchy M hM (InternalEmpty M (model_zermelo_of_zf hM)) =
      InternalPair M (model_zermelo_of_zf hM) (InternalEmpty M (model_zermelo_of_zf hM))
        (InternalEmpty M (model_zermelo_of_zf hM)) := by
  let hz := model_zermelo_of_zf hM
  apply zermelo_extensionality hz
  intro z
  rw [internal_hierarchy_mem, internal_pair_spec, or_self]
  constructor
  · intro h
    apply zermelo_extensionality hz
    intro w
    constructor
    · intro hw
      obtain ⟨y, hy, _⟩ := h w hw
      exact False.elim (internal_empty_spec hz y hy)
    · intro hw
      exact False.elim (internal_empty_spec hz w hw)
  · rintro rfl w hw
    exact False.elim (internal_empty_spec hz w hw)

private noncomputable def SeedStep (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (a x b : M.α) : M.α :=
  haveI := Classical.propDecidable
  if x = InternalEmpty M hM then a else b

private theorem seed_step_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (a : M.α) :
    M.DefinableTerm (fun v : Fin 2 → M.α => SeedStep M hM a (v 0) (v 1)) := by
  classical
  apply M.term_ite (M.term_eq (M.term_var 0) (M.term_param (InternalEmpty M hM)))
    (M.term_param a) (M.term_var 1)

private noncomputable def InternalEncode (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (a x : M.α) : M.α :=
  InternalRecursor M hM (SeedStep M (model_zermelo_of_zf hM) a)
    (seed_step_definable M (model_zermelo_of_zf hM) a) x

private theorem internal_encode_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (a : M.α) :
    M.DefinableTerm (fun v : Unit → M.α => InternalEncode M hM a (v ())) :=
  internal_recursor_definable M hM _ _

private theorem internal_encode_empty {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a : M.α) : InternalEncode M hM a (InternalEmpty M (model_zermelo_of_zf hM)) = a := by
  obtain ⟨b, hb, he⟩ := internal_recursor_eq hM (SeedStep M (model_zermelo_of_zf hM) a)
    (seed_step_definable M (model_zermelo_of_zf hM) a) (InternalEmpty M (model_zermelo_of_zf hM))
  change InternalEncode M hM a (InternalEmpty M (model_zermelo_of_zf hM)) =
    SeedStep M (model_zermelo_of_zf hM) a (InternalEmpty M (model_zermelo_of_zf hM)) b at he
  simpa only [SeedStep, ↓reduceIte] using he

private theorem internal_encode_members {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) (hx : x ≠ InternalEmpty M (model_zermelo_of_zf hM)) (z : M.α) :
    M.mem z (InternalEncode M hM a x) ↔ ∃ y, M.mem y x ∧ InternalEncode M hM a y = z := by
  obtain ⟨b, hb, he⟩ := internal_recursor_eq hM (SeedStep M (model_zermelo_of_zf hM) a)
    (seed_step_definable M (model_zermelo_of_zf hM) a) x
  change InternalEncode M hM a x = SeedStep M (model_zermelo_of_zf hM) a x b at he
  have he' : InternalEncode M hM a x = b := by simpa only [SeedStep, ite_eq_right hx] using he
  rw [he']
  exact hb z

private theorem internal_nonempty {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x : M.α} (hx : x ≠ InternalEmpty M hM) : ∃ y, M.mem y x := by
  by_contra h
  apply hx
  apply zermelo_extensionality hM
  intro y
  exact iff_of_false (fun hy => h ⟨y, hy⟩) (internal_empty_spec hM y)

private theorem internal_seed_in_tc_encode {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) : M.mem a (InternalTC M hM (InternalEncode M hM a x)) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun x => M.mem a (InternalTC M hM (InternalEncode M hM a x))) := by
    apply M.term_mem (M.term_param a)
    exact M.term_comp (g := fun v _ => InternalEncode M hM a (v ()))
      (internal_tc_definable M hM) (fun _ => internal_encode_definable M hM a)
  apply zermelo_induction hz hd _ x
  intro y ih
  by_cases hy : y = InternalEmpty M hz
  · subst y
    rw [internal_encode_empty]
    exact internal_tc_contains hM a
  · obtain ⟨z, hz'⟩ := internal_nonempty hz hy
    have henc := (internal_encode_members hM a y hy _).mpr ⟨z, hz', rfl⟩
    exact internal_tc_of_mem hM henc a (ih z hz')

private theorem internal_encode_not_mem_seed {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) : ¬M.mem (InternalEncode M hM a x) a := by
  intro h
  exact internal_tc_no_above hM h (internal_seed_in_tc_encode hM a x)

private theorem internal_encode_eq_seed {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) : InternalEncode M hM a x = a ↔ x = InternalEmpty M (model_zermelo_of_zf hM) := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨y, hy⟩ := internal_nonempty (model_zermelo_of_zf hM) hx
    have hm := (internal_encode_members hM a x hx _).mpr ⟨y, hy, rfl⟩
    rw [h] at hm
    exact internal_encode_not_mem_seed hM a y hm
  · rintro rfl
    exact internal_encode_empty hM a

private theorem internal_encode_injective {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a : M.α) : Function.Injective (InternalEncode M hM a) := by
  let hz := model_zermelo_of_zf hM
  have hterm {α : Type} (i : α) : M.DefinableTerm (fun v => InternalEncode M hM a (v i)) :=
    M.term_comp (g := fun v _ => v i) (internal_encode_definable M hM a) (fun _ => M.term_var i)
  have hd : UnaryDefinable M (fun x => ∀ y, InternalEncode M hM a x = InternalEncode M hM a y → x = y) := by
    apply M.definable_forall_term
    exact M.definable_imp (M.term_eq (hterm (Sum.inl ())) (hterm (Sum.inr ())))
      (M.definable_eq (Sum.inl ()) (Sum.inr ()))
  have hind := zermelo_induction hz hd
  apply hind
  intro x ih y he
  by_cases hx : x = InternalEmpty M hz
  · subst x
    exact ((internal_encode_eq_seed hM a y).mp (he.symm.trans (internal_encode_empty hM a))).symm
  · have hy : y ≠ InternalEmpty M hz := by
      intro hy
      subst y
      exact hx ((internal_encode_eq_seed hM a x).mp (he.trans (internal_encode_empty hM a)))
    apply zermelo_extensionality hz
    intro z
    constructor
    · intro hzx
      have henc := (internal_encode_members hM a x hx _).mpr ⟨z, hzx, rfl⟩
      rw [he] at henc
      obtain ⟨w, hwy, hw⟩ := (internal_encode_members hM a y hy _).mp henc
      have hzw := ih z hzx w hw.symm
      exact hzw ▸ hwy
    · intro hzy
      have henc := (internal_encode_members hM a y hy _).mpr ⟨z, hzy, rfl⟩
      rw [← he] at henc
      obtain ⟨w, hwx, hw⟩ := (internal_encode_members hM a x hx _).mp henc
      exact ih w hwx z hw ▸ hwx

private theorem internal_encode_membership {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x y : M.α) :
    M.mem (InternalEncode M hM a x) (InternalEncode M hM a y) ↔ M.mem x y := by
  by_cases hy : y = InternalEmpty M (model_zermelo_of_zf hM)
  · subst y
    rw [internal_encode_empty]
    exact iff_of_false (internal_encode_not_mem_seed hM a x)
      (internal_empty_spec (model_zermelo_of_zf hM) x)
  · rw [internal_encode_members hM a y hy]
    constructor
    · rintro ⟨z, hz, he⟩
      exact internal_encode_injective hM a he ▸ hz
    · exact fun hx => ⟨x, hx, rfl⟩
private theorem internal_empty_in_tc {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : M.mem (InternalEmpty M (model_zermelo_of_zf hM)) (InternalTC M hM x) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun x => M.mem (InternalEmpty M hz) (InternalTC M hM x)) := by
    apply M.term_mem (M.term_param (InternalEmpty M hz))
    exact internal_tc_definable M hM
  apply zermelo_induction hz hd _ x
  intro y ih
  by_cases hy : y = InternalEmpty M hz
  · subst y
    exact internal_tc_contains hM _
  · obtain ⟨z, hz'⟩ := internal_nonempty hz hy
    exact internal_tc_of_mem hM hz' _ (ih z hz')

private theorem internal_chain_cases {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x : M.α} (hx : InternalChain M x) : x = InternalEmpty M hM ∨
      ∃ y, InternalChain M y ∧ x = InternalPair M hM y y := by
  by_cases he : x = InternalEmpty M hM
  · exact .inl he
  · obtain ⟨y, hy⟩ := internal_nonempty hM he
    refine .inr ⟨y, internal_chain_mem hx hy, zermelo_extensionality hM (fun z => ?_)⟩
    rw [internal_pair_spec, or_self]
    exact ⟨fun hz => internal_chain_thin hx z y hz hy, fun he => he ▸ hy⟩

private theorem internal_empty_chain {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    InternalChain M (InternalEmpty M hM) := by
  let e := InternalEmpty M hM
  refine ⟨InternalPair M hM e e, ?_, (internal_pair_spec hM _ _ _).mpr (.inl rfl), ?_⟩
  · intro y hy z hz
    have he := ((internal_pair_spec hM e e y).mp hy).elim id id
    rw [he] at hz
    exact False.elim (internal_empty_spec hM z hz)
  · intro y hy z w hz hw
    have he := ((internal_pair_spec hM e e y).mp hy).elim id id
    rw [he] at hz
    exact False.elim (internal_empty_spec hM z hz)

private theorem internal_chain_cover {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (c : M.α) : ∀ d, InternalChain M d → M.mem c (InternalTC M hM d) → c ≠ d →
      M.mem (InternalPair M (model_zermelo_of_zf hM) c c) (InternalTC M hM d) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun d => InternalChain M d → M.mem c (InternalTC M hM d) → c ≠ d →
      M.mem (InternalPair M hz c c) (InternalTC M hM d)) := by
    apply M.definable_imp (internal_chain_definable M ())
    apply M.definable_imp (M.term_mem (M.term_param c) (internal_tc_definable M hM))
    apply M.definable_imp (M.definable_not (M.term_eq (M.term_param c) (M.term_var ())))
    exact M.term_mem (M.term_param (InternalPair M hz c c)) (internal_tc_definable M hM)
  apply zermelo_induction hz hd
  intro d ih hdc hcd hne
  obtain he | ⟨e, hec, hde⟩ := internal_chain_cases hz hdc
  · subst d
    rcases (internal_tc_unfold hM _ c).mp hcd with he | ⟨z, hz', _⟩
    · exact False.elim (hne he)
    · exact False.elim (internal_empty_spec hz z hz')
  · have hed : M.mem e d := by
      rw [hde, internal_pair_spec]
      exact .inl rfl
    rcases (internal_tc_unfold hM d c).mp hcd with he | ⟨v, hv, hcv⟩
    · exact False.elim (hne he)
    · have hve : v = e := by
        rw [hde, internal_pair_spec] at hv
        exact hv.elim id id
      subst v
      by_cases hce : c = e
      · subst c
        rw [← hde]
        exact internal_tc_contains hM d
      · exact internal_tc_of_mem hM hed _ (ih e hed hec hcv hce)

private theorem internal_chain_shift {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {c d : M.α} (hd : InternalChain M d) (hcd : M.mem c (InternalTC M hM d)) :
    M.mem (InternalPair M (model_zermelo_of_zf hM) c c)
      (InternalTC M hM (InternalPair M (model_zermelo_of_zf hM) d d)) := by
  let hz := model_zermelo_of_zf hM
  by_cases he : c = d
  · subst c
    exact internal_tc_contains hM _
  · have h := internal_chain_cover hM c d hd hcd he
    exact internal_tc_of_mem hM ((internal_pair_spec hz d d d).mpr (.inl rfl)) _ h

private theorem internal_chains_comparable {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (c : M.α) : InternalChain M c → ∀ d, InternalChain M d →
      M.mem c (InternalTC M hM d) ∨ M.mem d (InternalTC M hM c) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun c => InternalChain M c → ∀ d, InternalChain M d →
      M.mem c (InternalTC M hM d) ∨ M.mem d (InternalTC M hM c)) := by
    apply M.definable_imp (internal_chain_definable M ())
    apply M.definable_forall_term
    exact M.definable_imp (internal_chain_definable M (Sum.inr ()))
      (M.definable_or (internal_tc_mem_definable M hM (Sum.inl ()) (Sum.inr ()))
        (internal_tc_mem_definable M hM (Sum.inr ()) (Sum.inl ())))
  apply zermelo_induction hz hd _ c
  intro x ih hxc d hdc
  obtain he | ⟨y, hyc, hxy⟩ := internal_chain_cases hz hxc
  · subst x
    exact .inl (internal_empty_in_tc hM d)
  · have hyx : M.mem y x := by
      rw [hxy, internal_pair_spec]
      exact .inl rfl
    rcases ih y hyx hyc d hdc with hyd | hdy
    · by_cases he : y = d
      · subst d
        exact .inr ((internal_tc_spec hM x).1 x (internal_tc_contains hM x) y hyx)
      · left
        rw [hxy]
        exact internal_chain_cover hM y d hdc hyd he
    · exact .inr (internal_tc_of_mem hM hyx d hdy)

private theorem internal_transitive_chain_small {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x : M.α} (hx : InternalChain M x) (ht : InternalTransitive M x) :
    x = InternalEmpty M hM ∨ x = InternalPair M hM (InternalEmpty M hM) (InternalEmpty M hM) := by
  obtain he | ⟨y, hy, hxy⟩ := internal_chain_cases hM hx
  · exact .inl he
  · right
    have hye : y = InternalEmpty M hM := by
      apply zermelo_extensionality hM
      intro z
      apply iff_of_false _ (internal_empty_spec hM z)
      intro hzy
      have hyx : M.mem y x := hxy ▸ (internal_pair_spec hM y y y).mpr (.inl rfl)
      have hzx := ht y hyx z hzy
      have hze : z = y := internal_chain_thin hx z y hzx hyx
      exact zermelo_mem_irrefl hM y (hze ▸ hzy)
    exact hxy.trans (hye ▸ rfl)
private def ChainBounded (M : MembershipStructure.{u}) (hM : M.Models zfTheory) (x : M.α) : Prop :=
  ∃ c, InternalChain M c ∧ ∀ y, M.mem y x → InternalChain M y → M.mem y (InternalTC M hM c)

private def ChainClass (M : MembershipStructure.{u}) (hM : M.Models zfTheory) (x : M.α) : Prop :=
  InternalTransitive M x ∧ ChainBounded M hM x

private def ChainUniverse (M : MembershipStructure.{u}) (hM : M.Models zfTheory) : Set M.α :=
  {x | ∃ t, ChainClass M hM t ∧ M.mem x t}

private theorem chain_bounded_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    {α : Type} (i : α) : M.Definable (fun v => ChainBounded M hM (v i)) := by
  apply M.definable_exists_term
  apply M.definable_and (internal_chain_definable M (Sum.inr ()))
  apply M.definable_forall_term
  apply M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl i)))
  exact M.definable_imp (internal_chain_definable M (Sum.inr ()))
    (internal_tc_mem_definable M hM (Sum.inr ()) (Sum.inl (Sum.inr ())))

private theorem chain_class_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    {α : Type} (i : α) : M.Definable (fun v => ChainClass M hM (v i)) :=
  M.definable_and (internal_transitive_definable M i) (chain_bounded_definable M hM i)

private theorem chain_universe_definable (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    {α : Type} (i : α) : M.Definable (fun v => v i ∈ ChainUniverse M hM) := by
  apply M.definable_exists_term
  exact M.definable_and (chain_class_definable M hM (Sum.inr ()))
    (M.definable_mem (Sum.inl i) (Sum.inr ()))

private theorem chain_bounded_subset {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : InternalSubset M x y) (hy : ChainBounded M hM y) :
    ChainBounded M hM x := by
  obtain ⟨c, hc, hb⟩ := hy
  exact ⟨c, hc, fun z hz hc' => hb z (hxy z hz) hc'⟩

private theorem chain_bounded_union {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hx : ChainBounded M hM x) (hy : ChainBounded M hM y) :
    ChainBounded M hM (InternalBinaryUnion M (model_zermelo_of_zf hM) x y) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨d, hd, hyd⟩ := hy
  rcases internal_chains_comparable hM c hc d hd with hcd | hdc
  · refine ⟨d, hd, ?_⟩
    intro z hz hzc
    rcases (internal_binary_union_spec (model_zermelo_of_zf hM) x y z).mp hz with hzx | hzy
    · exact internal_tc_mono hM hcd z (hxc z hzx hzc)
    · exact hyd z hzy hzc
  · refine ⟨c, hc, ?_⟩
    intro z hz hzc
    rcases (internal_binary_union_spec (model_zermelo_of_zf hM) x y z).mp hz with hzx | hzy
    · exact hxc z hzx hzc
    · exact internal_tc_mono hM hdc z (hyd z hzy hzc)

private theorem chain_bounded_power {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : ChainBounded M hM x) :
    ChainBounded M hM (InternalPower M (model_zermelo_of_zf hM) x) := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨c, hc, hb⟩ := hx
  refine ⟨InternalPair M hz c c, internal_chain_singleton hz hc, ?_⟩
  intro y hy hyc
  obtain he | ⟨z, hzc, hyz⟩ := internal_chain_cases hz hyc
  · subst y
    exact internal_empty_in_tc hM _
  · have hzmem : M.mem z y := hyz ▸ (internal_pair_spec hz z z z).mpr (.inl rfl)
    have hzx := (internal_power_spec hz x y).mp hy z hzmem
    have hzc' := hb z hzx hzc
    rw [hyz]
    exact internal_chain_shift hM hc hzc'

private theorem chain_bounded_ordinal {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : M.IsInternalOrdinal x) : ChainBounded M hM x := by
  let hz := model_zermelo_of_zf hM
  let e := InternalEmpty M hz
  let c := InternalPair M hz e e
  have hc : InternalChain M c := internal_chain_singleton hz (internal_empty_chain hz)
  refine ⟨c, hc, ?_⟩
  intro y hy hyc
  have hyt : InternalTransitive M y := fun z hz' w hw => hx.2 y hy w z hw hz'
  rcases internal_transitive_chain_small hz hyc hyt with he | he
  · rw [he]
    exact internal_empty_in_tc hM c
  · change y = c at he
    rw [he]
    exact internal_tc_contains hM c

private theorem chain_class_union {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hx : ChainClass M hM x) (hy : ChainClass M hM y) :
    ChainClass M hM (InternalBinaryUnion M (model_zermelo_of_zf hM) x y) :=
  ⟨internal_transitive_union (model_zermelo_of_zf hM) hx.1 hy.1, chain_bounded_union hM hx.2 hy.2⟩

private theorem chain_class_extend {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hx : ChainClass M hM x)
    (hy : InternalSubset M y (InternalPower M (model_zermelo_of_zf hM) x)) :
    ChainClass M hM (InternalBinaryUnion M (model_zermelo_of_zf hM) x y) := by
  let hz := model_zermelo_of_zf hM
  refine ⟨?_, chain_bounded_union hM hx.2 (chain_bounded_subset hM hy (chain_bounded_power hM hx.2))⟩
  intro z hzu w hwz
  rw [internal_binary_union_spec] at hzu ⊢
  rcases hzu with hzx | hzy
  · exact .inl (hx.1 z hzx w hwz)
  · exact .inl ((internal_power_spec hz x z).mp (hy z hzy) w hwz)

private theorem chain_class_self_mem {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : ChainClass M hM x) : x ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  refine ⟨InternalBinaryUnion M hz x (InternalPower M hz x),
    chain_class_extend hM hx (fun _ h => h), ?_⟩
  exact (internal_binary_union_spec hz _ _ _).mpr (.inr
    ((internal_power_spec hz x x).mpr (fun _ h => h)))

private theorem chain_universe_transitive {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : M.mem x y) (hy : y ∈ ChainUniverse M hM) :
    x ∈ ChainUniverse M hM := by
  obtain ⟨t, ht, hyt⟩ := hy
  exact ⟨t, ht, ht.1 y hyt x hxy⟩

private theorem chain_universe_supertransitive {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : InternalSubset M x y) (hy : y ∈ ChainUniverse M hM) :
    x ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨t, ht, hyt⟩ := hy
  refine ⟨InternalBinaryUnion M hz t (InternalPower M hz t),
    chain_class_extend hM ht (fun _ h => h), ?_⟩
  exact (internal_binary_union_spec hz _ _ _).mpr (.inr
    ((internal_power_spec hz t x).mpr (fun z hz' => ht.1 y hyt z (hxy z hz'))))

private theorem chain_universe_ordinals {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : M.IsInternalOrdinal x) : x ∈ ChainUniverse M hM := by
  apply chain_class_self_mem hM
  exact ⟨fun y hy z hz => hx.1 z y hz hy, chain_bounded_ordinal hM hx⟩

private def relativizeBounded (D : MembershipFormula Unit) {α : Type} :
    {n : ℕ} → setMembershipLanguage.BoundedFormula α n → setMembershipLanguage.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t s => .equal t s
  | _, .rel r ts => .rel r ts
  | _, .imp p q => .imp (relativizeBounded D p) (relativizeBounded D q)
  | n, .all p => .all ((BoundedFormula.relabel (fun _ => Sum.inr (Fin.last n)) D).imp
      (relativizeBounded D p))

private theorem relativize_term {M : MembershipStructure.{u}} (D : Set M.α) {α : Type}
    (t : setMembershipLanguage.Term α) (v : α → D) :
    @Term.realize setMembershipLanguage M.α M.str α (Subtype.val ∘ v) t =
      (@Term.realize setMembershipLanguage D (M.restrict D).str α v t).val := by
  cases t with
  | var x => rfl
  | func f ts => exact Empty.elim f

private theorem relativize_realize (M : MembershipStructure.{u}) (D : Set M.α)
    (φ : MembershipFormula Unit) (hφ : ∀ x, x ∈ D ↔ M.Realize φ (fun _ => x))
    {α : Type} {n : ℕ} (p : setMembershipLanguage.BoundedFormula α n)
    (v : α → D) (w : Fin n → D) :
    @BoundedFormula.Realize setMembershipLanguage M.α M.str
      α n (relativizeBounded φ p) (Subtype.val ∘ v) (Subtype.val ∘ w) ↔
    @BoundedFormula.Realize setMembershipLanguage D (M.restrict D).str
      α n p v w := by
  let := M.str
  induction p with
  | falsum => rfl
  | equal t s =>
    change t.realize _ = s.realize _ ↔ _
    have hvw : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ w) = Subtype.val ∘ Sum.elim v w := by
      funext i
      cases i <;> rfl
    rw [hvw, relativize_term, relativize_term]
    exact Subtype.val_injective.eq_iff
  | rel r ts =>
    rcases r with ⟨hr⟩
    subst hr
    change @Structure.RelMap _ M M.str _ membershipSymbol (fun i => (ts i).realize _) ↔ _
    rw [relMap_membershipSymbol]
    have hvw : Sum.elim (Subtype.val ∘ v) (Subtype.val ∘ w) = Subtype.val ∘ Sum.elim v w := by
      funext i
      cases i <;> rfl
    rw [hvw, relativize_term, relativize_term]
    rfl
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | @all n p hp =>
    change (∀ x, (BoundedFormula.relabel (fun _ => Sum.inr (Fin.last n)) φ).Realize
      (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ w) x) →
      (relativizeBounded φ p).Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ w) x)) ↔ _
    have hc (x : M.α) :
        (BoundedFormula.relabel (fun _ => Sum.inr (Fin.last n)) φ).Realize
          (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ w) x) ↔ x ∈ D := by
      rw [BoundedFormula.realize_relabel]
      have he1 : Sum.elim (Subtype.val ∘ v)
          (Fin.snoc (Subtype.val ∘ w) x ∘ Fin.castAdd 0) ∘
          (fun _ : Unit => Sum.inr (Fin.last n)) = fun _ => x := by
        funext i
        simp
      have he2 : (Fin.snoc (Subtype.val ∘ w) x ∘ Fin.natAdd (n + 1) : Fin 0 → M.α) =
          Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [he1, he2]
      exact (hφ x).symm
    have hsnoc (x : D) : Fin.snoc (Subtype.val ∘ w) x.val = Subtype.val ∘ Fin.snoc w x := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h x
      apply (hp (Fin.snoc w x)).mp
      rw [← hsnoc]
      exact h x.val ((hc x.val).mpr x.property)
    · intro h x hx
      let y : D := ⟨x, (hc x).mp hx⟩
      rw [hsnoc y]
      exact (hp (Fin.snoc w y)).mpr (h y)

private noncomputable def InternalSuccessor (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x : M.α) : M.α :=
  InternalBinaryUnion M hM x (InternalPair M hM x x)

private theorem internal_successor_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x z : M.α) : M.mem z (InternalSuccessor M hM x) ↔ M.mem z x ∨ z = x := by
  rw [InternalSuccessor, internal_binary_union_spec, internal_pair_spec, or_self]

private theorem internal_successor_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.DefinableTerm (fun v : Unit → M.α => InternalSuccessor M hM (v ())) := by
  apply M.term_comp (g := fun v => ![v (), InternalPair M hM (v ()) (v ())])
    (internal_binary_union_definable M hM)
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
  · exact M.term_var ()
  · exact M.term_comp (g := fun v _ => v ()) (internal_pair_definable M hM) (fun _ => M.term_var ())

private def InternalInductive (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x : M.α) : Prop := M.mem (InternalEmpty M hM) x ∧
      ∀ y, M.mem y x → M.mem (InternalSuccessor M hM y) x

private theorem internal_inductive_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i : α) : M.Definable (fun v => InternalInductive M hM (v i)) := by
  apply M.definable_and (M.term_mem (M.term_param (InternalEmpty M hM)) (M.term_var i))
  apply M.definable_forall_term
  apply M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl i))
  apply M.term_mem _ (M.term_var (Sum.inl i))
  exact M.term_comp (g := fun v _ => v (Sum.inr ())) (internal_successor_definable M hM)
    (fun _ => M.term_var (Sum.inr ()))

private theorem internal_inductive_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    ∃ x, InternalInductive M hM x := by
  have hinf := (realize_infinitySentence M).mp
    ((realize_sentence M _).mp (hM.2 _ infinitySentence_mem_zermeloTheory))
  obtain ⟨w, ⟨e, he, hew⟩, hw⟩ := hinf
  have heq : e = InternalEmpty M hM := zermelo_extensionality hM (fun z =>
    iff_of_false (he z) (internal_empty_spec hM z))
  refine ⟨w, heq ▸ hew, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyw⟩ := hw x hx
  have hyq : y = InternalSuccessor M hM x := zermelo_extensionality hM (fun z =>
    (hy z).trans (internal_successor_spec hM x z).symm)
  exact hyq ▸ hyw

private def InternalNatural (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (x : M.α) : Prop := ∀ w, InternalInductive M hM w → M.mem x w

private theorem internal_natural_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i : α) : M.Definable (fun v => InternalNatural M hM (v i)) := by
  apply M.definable_forall_term
  exact M.definable_imp (internal_inductive_definable M hM (Sum.inr ()))
    (M.definable_mem (Sum.inl i) (Sum.inr ()))

private theorem internal_omega_exists {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    ∃ w, ∀ x, M.mem x w ↔ InternalNatural M hM x := by
  obtain ⟨u, hu⟩ := internal_inductive_exists hM
  obtain ⟨w, hw⟩ := zermelo_separate hM (internal_natural_definable M hM ()) u
  exact ⟨w, fun x => (hw x).trans ⟨And.right, fun h => ⟨h u hu, h⟩⟩⟩

private noncomputable def InternalOmega (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    M.α := (internal_omega_exists hM).choose

private theorem internal_omega_spec {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (x : M.α) : M.mem x (InternalOmega M hM) ↔ InternalNatural M hM x :=
  (internal_omega_exists hM).choose_spec x

private theorem internal_omega_inductive {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    InternalInductive M hM (InternalOmega M hM) := by
  constructor
  · exact (internal_omega_spec hM _).mpr (fun w hw => hw.1)
  · intro x hx
    exact (internal_omega_spec hM _).mpr (fun w hw => hw.2 x ((internal_omega_spec hM x).mp hx w hw))

private theorem internal_natural_induction {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {p : M.α → Prop} (hp : UnaryDefinable M p)
    (he : p (InternalEmpty M hM))
    (hs : ∀ x, M.mem x (InternalOmega M hM) → p x → p (InternalSuccessor M hM x)) :
    ∀ x, M.mem x (InternalOmega M hM) → p x := by
  obtain ⟨s, hsep⟩ := zermelo_separate hM hp (InternalOmega M hM)
  have hind : InternalInductive M hM s := by
    refine ⟨(hsep _).mpr ⟨(internal_omega_inductive hM).1, he⟩, ?_⟩
    intro x hx
    obtain ⟨hxw, hxp⟩ := (hsep x).mp hx
    exact (hsep _).mpr ⟨(internal_omega_inductive hM).2 x hxw, hs x hxw hxp⟩
  intro x hx
  exact ((hsep x).mp ((internal_omega_spec hM x).mp hx s hind)).2

private theorem internal_omega_transitive {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    InternalTransitive M (InternalOmega M hM) := by
  have hd : UnaryDefinable M (fun x => InternalSubset M x (InternalOmega M hM)) := by
    apply M.definable_forall_term
    exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl ()))
      (M.term_mem (M.term_var (Sum.inr ())) (M.term_param (InternalOmega M hM)))
  apply internal_natural_induction hM hd (internal_subset_empty hM _)
  intro x hx ih y hy
  rcases (internal_successor_spec hM x y).mp hy with hyx | rfl
  · exact ih y hyx
  · exact hx

private theorem internal_transitive_successor {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {x : M.α} (hx : InternalTransitive M x) : InternalTransitive M (InternalSuccessor M hM x) := by
  intro y hy z hz
  rw [internal_successor_spec] at hy ⊢
  rcases hy with hy | rfl
  · exact .inl (hx y hy z hz)
  · exact .inl hz

private theorem internal_omega_ordinal {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    M.IsInternalOrdinal (InternalOmega M hM) := by
  refine ⟨fun x y hxy hy => internal_omega_transitive hM y hy x hxy, ?_⟩
  have ht : ∀ x, M.mem x (InternalOmega M hM) → InternalTransitive M x := by
    apply internal_natural_induction hM (internal_transitive_definable M ())
    · intro y hy
      exact False.elim (internal_empty_spec hM y hy)
    · exact fun x _ hx => internal_transitive_successor hM hx
  intro y hy z t hzt hty
  exact ht y hy t hty z hzt

private theorem internal_hierarchy_transitive {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : InternalTransitive M (InternalHierarchy M hM x) := by
  have hd : UnaryDefinable M (fun x => InternalTransitive M (InternalHierarchy M hM x)) := by
    exact M.definable_preimage (f := fun v _ => InternalHierarchy M hM (v ()))
      (internal_transitive_definable M ()) (fun _ => internal_hierarchy_definable M hM)
  apply zermelo_induction (model_zermelo_of_zf hM) hd _ x
  intro a ih z hz w hw
  rw [internal_hierarchy_mem] at hz ⊢
  intro v hv
  obtain ⟨y, hy, hwy⟩ := hz w hw
  exact ⟨y, hy, ih y hy w hwy v hv⟩

private theorem internal_hierarchy_mono {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hxy : M.mem x y) :
    InternalSubset M (InternalHierarchy M hM x) (InternalHierarchy M hM y) := by
  intro z hz
  rw [internal_hierarchy_mem]
  exact fun w hw => ⟨x, hxy, internal_hierarchy_transitive hM x z hz w hw⟩

private theorem internal_hierarchy_successor {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : InternalHierarchy M hM (InternalSuccessor M (model_zermelo_of_zf hM) x) =
      InternalPower M (model_zermelo_of_zf hM) (InternalHierarchy M hM x) := by
  let hz := model_zermelo_of_zf hM
  apply zermelo_extensionality hz
  intro z
  rw [internal_hierarchy_mem, internal_power_spec]
  apply forall_congr'
  intro w
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨y, hy, hwy⟩
    rcases (internal_successor_spec hz x y).mp hy with hyx | rfl
    · exact internal_hierarchy_mono hM hyx w hwy
    · exact hwy
  · intro hw
    exact ⟨x, (internal_successor_spec hz x x).mpr (.inr rfl), hw⟩

private theorem internal_chains_have_finite_rank {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) : InternalChain M x → ∃ n,
      M.mem n (InternalOmega M (model_zermelo_of_zf hM)) ∧ M.mem x (InternalHierarchy M hM n) := by
  let hz := model_zermelo_of_zf hM
  have hd : UnaryDefinable M (fun x => InternalChain M x → ∃ n,
      M.mem n (InternalOmega M hz) ∧ M.mem x (InternalHierarchy M hM n)) := by
    apply M.definable_imp (internal_chain_definable M ())
    apply M.definable_exists_term
    apply M.definable_and (M.term_mem (M.term_var (Sum.inr ())) (M.term_param (InternalOmega M hz)))
    apply M.term_mem (M.term_var (Sum.inl ()))
    exact M.term_comp (g := fun v _ => v (Sum.inr ())) (internal_hierarchy_definable M hM)
      (fun _ => M.term_var (Sum.inr ()))
  apply zermelo_induction hz hd _ x
  intro a ih hac
  obtain he | ⟨b, hbc, hab⟩ := internal_chain_cases hz hac
  · subst a
    refine ⟨InternalEmpty M hz, (internal_omega_inductive hz).1, ?_⟩
    rw [internal_hierarchy_empty, internal_pair_spec]
    exact .inl rfl
  · have hba : M.mem b a := hab ▸ (internal_pair_spec hz b b b).mpr (.inl rfl)
    obtain ⟨n, hn, hbn⟩ := ih b hba hbc
    refine ⟨InternalSuccessor M hz n, (internal_omega_inductive hz).2 n hn, ?_⟩
    rw [internal_hierarchy_successor, internal_power_spec]
    intro z hz'
    have hzb : z = b := by
      rw [hab, internal_pair_spec] at hz'
      exact hz'.elim id id
    exact hzb ▸ hbn

private theorem internal_set_of_chains {M : MembershipStructure.{u}} (hM : M.Models zfTheory) :
    ∃ C, ∀ x, M.mem x C ↔ InternalChain M x := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨B, hB⟩ := zf_image hM (f := InternalHierarchy M hM)
    (internal_hierarchy_definable M hM) (InternalOmega M hz)
  obtain ⟨C, hC⟩ := zermelo_separate hz (internal_chain_definable M ()) (InternalUnion M hz B)
  refine ⟨C, fun x => (hC x).trans ?_⟩
  constructor
  · exact And.right
  · intro hx
    obtain ⟨n, hn, hxn⟩ := internal_chains_have_finite_rank hM x hx
    exact ⟨(internal_union_spec hz _ _).mpr ⟨_, (hB _).mpr ⟨n, hn, rfl⟩, hxn⟩, hx⟩

private def relativizeWithParameters {α : Type} (n : ℕ)
    (D : MembershipFormula (Fin n ⊕ Unit)) :
    {k : ℕ} → setMembershipLanguage.BoundedFormula α k →
      setMembershipLanguage.BoundedFormula (Fin n ⊕ α) k
  | _, .falsum => .falsum
  | _, .equal t s =>
      .equal (t.relabel (Sum.map Sum.inr id)) (s.relabel (Sum.map Sum.inr id))
  | _, .rel r ts => .rel r (fun i => (ts i).relabel (Sum.map Sum.inr id))
  | _, .imp p q => .imp (relativizeWithParameters n D p) (relativizeWithParameters n D q)
  | k, .all p => .all ((BoundedFormula.relabel
      (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (Fin.last k))) D).imp
      (relativizeWithParameters n D p))

private theorem relativizeWithParameters_realize (M : MembershipStructure.{u}) (D : Set M.α)
    (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) (a : Fin n → M.α)
    (hφ : ∀ x, x ∈ D ↔ M.Realize φ (Sum.elim a (fun _ => x)))
    {α : Type} {k : ℕ} (p : setMembershipLanguage.BoundedFormula α k)
    (v : α → D) (w : Fin k → D) :
    @BoundedFormula.Realize setMembershipLanguage M.α M.str
      (Fin n ⊕ α) k (relativizeWithParameters n φ p) (Sum.elim a (Subtype.val ∘ v)) (Subtype.val ∘ w) ↔
    @BoundedFormula.Realize setMembershipLanguage D (M.restrict D).str
      α k p v w := by
  let := M.str
  have term_eq {k : ℕ} (t : setMembershipLanguage.Term (α ⊕ Fin k)) (w : Fin k → D) :
      (t.relabel (Sum.map Sum.inr id)).realize (Sum.elim (Sum.elim a (Subtype.val ∘ v)) (Subtype.val ∘ w)) =
        (@Term.realize setMembershipLanguage D (M.restrict D).str
          (α ⊕ Fin k) (Sum.elim v w) t).val := by
    rw [Term.realize_relabel]
    have henv : Sum.elim (Sum.elim a (Subtype.val ∘ v)) (Subtype.val ∘ w) ∘ Sum.map Sum.inr id =
        Subtype.val ∘ Sum.elim v w := by
      funext i
      cases i <;> rfl
    rw [henv]
    exact relativize_term D t (Sum.elim v w)
  induction p with
  | falsum => rfl
  | equal t s =>
    change (t.relabel _).realize _ = (s.relabel _).realize _ ↔ _
    rw [term_eq, term_eq]
    exact Subtype.val_injective.eq_iff
  | rel r ts =>
    rcases r with ⟨hr⟩
    subst hr
    change @Structure.RelMap _ M M.str _
      membershipSymbol (fun i => ((ts i).relabel _).realize _) ↔ _
    rw [relMap_membershipSymbol, term_eq, term_eq]
    rfl
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | @all k p hp =>
    change (∀ x, (BoundedFormula.relabel
      (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (Fin.last k))) φ).Realize
      (Sum.elim a (Subtype.val ∘ v)) (Fin.snoc (Subtype.val ∘ w) x) →
      (relativizeWithParameters n φ p).Realize (Sum.elim a (Subtype.val ∘ v))
        (Fin.snoc (Subtype.val ∘ w) x)) ↔ _
    have hc (x : M.α) :
        (BoundedFormula.relabel
          (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr (Fin.last k))) φ).Realize
          (Sum.elim a (Subtype.val ∘ v)) (Fin.snoc (Subtype.val ∘ w) x) ↔ x ∈ D := by
      rw [BoundedFormula.realize_relabel]
      have he1 : Sum.elim (Sum.elim a (Subtype.val ∘ v))
          (Fin.snoc (Subtype.val ∘ w) x ∘ Fin.castAdd 0) ∘
          Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr (Fin.last k)) =
            Sum.elim a (fun _ => x) := by
        funext i
        cases i <;> simp
      have he2 : (Fin.snoc (Subtype.val ∘ w) x ∘ Fin.natAdd (k + 1) : Fin 0 → M.α) =
          Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [he1, he2]
      exact (hφ x).symm
    have hsnoc (x : D) : Fin.snoc (Subtype.val ∘ w) x.val = Subtype.val ∘ Fin.snoc w x := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    constructor
    · intro h x
      apply (hp (Fin.snoc w x)).mp
      rw [← hsnoc]
      exact h x.val ((hc x.val).mpr x.property)
    · intro h x hx
      let y : D := ⟨x, (hc x).mp hx⟩
      rw [hsnoc y]
      exact (hp (Fin.snoc w y)).mpr (h y)

private theorem definable_submodel_formula (M : MembershipStructure.{u}) (D : Set M.α)
    (hD : UnaryDefinable M (· ∈ D)) {α : Type} [Finite α]
    (p : MembershipFormula α) :
    M.Definable (fun v : α → M.α =>
      ∃ hv : ∀ i, v i ∈ D, (M.restrict D).Realize p (fun i => ⟨v i, hv i⟩)) := by
  classical
  obtain ⟨n, a, φ, hφ⟩ := (definable_finite_parameters M _).mp hD
  let ψ : MembershipFormula (Fin n ⊕ α) := relativizeWithParameters n φ p
  have hr : M.Definable (fun v : α → M.α => M.Realize ψ (Sum.elim a v)) := by
    apply (definable_finite_parameters M _).mpr
    exact ⟨n, a, ψ, fun _ => Iff.rfl⟩
  let := M.str
  have hd : M.Definable (fun v : α → M.α => ∀ i, v i ∈ D) := by
    change Set.univ.Definable setMembershipLanguage {v | ∀ i, v i ∈ D}
    rw [Set.ofPred_forall]
    apply Set.definable_iInter_of_finite
    intro i
    exact M.definable_reindex hD (fun _ => i)
  have heq : (fun v : α → M.α => (∀ i, v i ∈ D) ∧ M.Realize ψ (Sum.elim a v)) =
      (fun v => ∃ hv : ∀ i, v i ∈ D, (M.restrict D).Realize p (fun i => ⟨v i, hv i⟩)) := by
    funext v
    apply propext
    constructor
    · rintro ⟨hv, hp⟩
      refine ⟨hv, ?_⟩
      have hh := relativizeWithParameters_realize M D n φ a (fun x => hφ (fun _ => x))
        p (fun i => ⟨v i, hv i⟩) Fin.elim0
      have hem : (Subtype.val ∘ (Fin.elim0 : Fin 0 → D)) = (Fin.elim0 : Fin 0 → M.α) :=
        funext (fun i => Fin.elim0 i)
      rw [hem] at hh
      exact hh.mp hp
    · rintro ⟨hv, hp⟩
      refine ⟨hv, ?_⟩
      have hh := relativizeWithParameters_realize M D n φ a (fun x => hφ (fun _ => x))
        p (fun i => ⟨v i, hv i⟩) Fin.elim0
      have hem : (Subtype.val ∘ (Fin.elim0 : Fin 0 → D)) = (Fin.elim0 : Fin 0 → M.α) :=
        funext (fun i => Fin.elim0 i)
      rw [hem] at hh
      exact hh.mpr hp
  rw [← heq]
  exact M.definable_and hd hr
private theorem definable_submodel_parameters (M : MembershipStructure.{u}) (D : Set M.α)
    (hD : UnaryDefinable M (· ∈ D)) (n : ℕ) (a : Fin n → D)
    (φ : MembershipFormula (Fin n ⊕ Unit)) :
    UnaryDefinable M (fun z => ∃ hz : z ∈ D,
      (M.restrict D).Realize φ (Sum.elim a (fun _ => ⟨z, hz⟩))) := by
  have h := definable_submodel_formula M D hD φ
  have hh : M.Definable (fun v : Unit → M.α =>
      ∃ hv : ∀ i, Sum.elim (fun i => (a i).val) v i ∈ D,
        (M.restrict D).Realize φ (fun i => ⟨Sum.elim (fun i => (a i).val) v i, hv i⟩)) := by
    apply M.definable_preimage (f := fun v => Sum.elim (fun i => (a i).val) v) h
    intro i
    cases i with
    | inl i => exact M.term_param (a i).val
    | inr i => exact M.term_var i
  have heq : (fun v : Unit → M.α =>
      ∃ hv : ∀ i, Sum.elim (fun i => (a i).val) v i ∈ D,
        (M.restrict D).Realize φ (fun i => ⟨Sum.elim (fun i => (a i).val) v i, hv i⟩)) =
      (fun v => ∃ hz : v () ∈ D,
        (M.restrict D).Realize φ (Sum.elim a (fun _ => ⟨v (), hz⟩))) := by
    funext v
    apply propext
    constructor
    · rintro ⟨hv, hφ⟩
      refine ⟨hv (.inr ()), ?_⟩
      convert hφ using 1
      funext i
      cases i <;> rfl
    · rintro ⟨hz, hφ⟩
      refine ⟨Sum.rec (fun i => (a i).property) (fun _ => hz), ?_⟩
      convert hφ using 1
      funext i
      cases i <;> rfl
  change M.Definable _
  rw [← heq]
  exact hh

private theorem internal_submodel_zermelo {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    (D : Set M.α) (hD : UnaryDefinable M (· ∈ D))
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D)
    (hs : ∀ {x y}, InternalSubset M x y → y ∈ D → x ∈ D)
    (he : InternalEmpty M hM ∈ D)
    (hp : ∀ x ∈ D, ∀ y ∈ D, InternalPair M hM x y ∈ D)
    (hu : ∀ x ∈ D, InternalUnion M hM x ∈ D)
    (hpow : ∀ x ∈ D, InternalPower M hM x ∈ D)
    (hw : ∃ w ∈ D, InternalInductive M hM w) : (M.restrict D).Models zermeloTheory := by
  have extensional : (M.restrict D).Realize extensionalitySentence Empty.elim := by
    rw [realize_sentence, realize_extensionalitySentence]
    intro x y h
    apply Subtype.ext
    apply zermelo_extensionality hM
    intro z
    constructor
    · intro hz
      exact (h ⟨z, ht hz x.property⟩).mp hz
    · intro hz
      exact (h ⟨z, ht hz y.property⟩).mpr hz
  have emptyH : (M.restrict D).Realize emptySentence Empty.elim := by
    rw [realize_sentence, realize_emptySentence]
    exact ⟨⟨InternalEmpty M hM, he⟩, fun z => internal_empty_spec hM z.val⟩
  have pairH : (M.restrict D).Realize pairingSentence Empty.elim := by
    rw [realize_sentence, realize_pairingSentence]
    intro x y
    refine ⟨⟨InternalPair M hM x.val y.val, hp _ x.property _ y.property⟩, fun z => ?_⟩
    change M.mem z.val (InternalPair M hM x.val y.val) ↔ z = x ∨ z = y
    rw [internal_pair_spec, Subtype.ext_iff, Subtype.ext_iff]
  have unionH : (M.restrict D).Realize unionSentence Empty.elim := by
    rw [realize_sentence, realize_unionSentence]
    intro x
    refine ⟨⟨InternalUnion M hM x.val, hu _ x.property⟩, fun z => ?_⟩
    change M.mem z.val (InternalUnion M hM x.val) ↔ ∃ a : D, M.mem a.val x.val ∧ M.mem z.val a.val
    rw [internal_union_spec]
    exact ⟨fun ⟨a, ha, hz⟩ => ⟨⟨a, ht ha x.property⟩, ha, hz⟩,
      fun ⟨a, ha, hz⟩ => ⟨a.val, ha, hz⟩⟩
  have powerH : (M.restrict D).Realize powersetSentence Empty.elim := by
    rw [realize_sentence, realize_powersetSentence]
    intro x
    refine ⟨⟨InternalPower M hM x.val, hpow _ x.property⟩, fun z => ?_⟩
    change M.mem z.val (InternalPower M hM x.val) ↔ ∀ a : D, M.mem a.val z.val → M.mem a.val x.val
    rw [internal_power_spec]
    exact ⟨fun h a ha => h a.val ha, fun h a ha => h ⟨a, ht ha z.property⟩ ha⟩
  have infiniteH : (M.restrict D).Realize infinitySentence Empty.elim := by
    rw [realize_sentence, realize_infinitySentence]
    obtain ⟨w, hwD, hwe, hws⟩ := hw
    refine ⟨⟨w, hwD⟩, ⟨⟨InternalEmpty M hM, he⟩, fun z => internal_empty_spec hM z.val, hwe⟩, ?_⟩
    intro x hx
    refine ⟨⟨InternalSuccessor M hM x.val, ht (hws _ hx) hwD⟩, ?_, hws _ hx⟩
    intro z
    change M.mem z.val (InternalSuccessor M hM x.val) ↔ M.mem z.val x.val ∨ z = x
    rw [internal_successor_spec, Subtype.ext_iff]
  refine ⟨⟨⟨InternalEmpty M hM, he⟩⟩, ?_⟩
  intro σ hσ
  rcases hσ with (hσ | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact extensional
    · exact emptyH
    · exact pairH
    · exact unionH
    · exact powerH
    · exact infiniteH
  · rw [realize_sentence, realize_separationSentence]
    intro a x
    let p : M.α → Prop := fun z => ∃ hz : z ∈ D,
      (M.restrict D).Realize φ (Sum.elim a (fun _ => ⟨z, hz⟩))
    obtain ⟨y, hy⟩ := zermelo_separate hM (definable_submodel_parameters M D hD n a φ) x.val
    have hyD : y ∈ D := hs (fun z hz => ((hy z).mp hz).1) x.property
    refine ⟨⟨y, hyD⟩, fun z => ?_⟩
    change M.mem z.val y ↔ M.mem z.val x.val ∧ _
    rw [hy z.val]
    exact and_congr_right fun _ =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.property, h⟩⟩
  · rw [realize_sentence, realize_inductionSentence]
    intro a h x
    let p : M.α → Prop := fun z => ∃ hz : z ∈ D,
      (M.restrict D).Realize φ (Sum.elim a (fun _ => ⟨z, hz⟩))
    have hd : UnaryDefinable M (fun z => z ∈ D → p z) :=
      M.definable_imp hD (definable_submodel_parameters M D hD n a φ)
    have hp : ∀ z, z ∈ D → p z := by
      apply zermelo_induction hM hd
      intro z ih hz
      refine ⟨hz, h ⟨z, hz⟩ ?_⟩
      intro y hy
      obtain ⟨_, hp⟩ := ih y.val hy y.property
      exact hp
    obtain ⟨_, hp⟩ := hp x.val x.property
    exact hp

private theorem internal_empty_ordinal {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    M.IsInternalOrdinal (InternalEmpty M hM) := by
  constructor
  · intro x y hxy hy
    exact False.elim (internal_empty_spec hM y hy)
  · intro y hy
    exact False.elim (internal_empty_spec hM y hy)

private theorem chain_universe_empty {M : MembershipStructure.{u}} (hM : M.Models zfTheory) :
    InternalEmpty M (model_zermelo_of_zf hM) ∈ ChainUniverse M hM :=
  chain_universe_ordinals hM (internal_empty_ordinal (model_zermelo_of_zf hM))

private theorem chain_universe_pair {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x y : M.α} (hx : x ∈ ChainUniverse M hM) (hy : y ∈ ChainUniverse M hM) :
    InternalPair M (model_zermelo_of_zf hM) x y ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  let u := InternalBinaryUnion M hz s t
  have huc : ChainClass M hM u := chain_class_union hM hs ht
  refine ⟨InternalBinaryUnion M hz u (InternalPower M hz u),
    chain_class_extend hM huc (fun _ h => h), ?_⟩
  apply (internal_binary_union_spec hz _ _ _).mpr
  right
  apply (internal_power_spec hz _ _).mpr
  intro z hz'
  rcases (internal_pair_spec hz x y z).mp hz' with rfl | rfl
  · exact (internal_binary_union_spec hz s t _).mpr (.inl hxs)
  · exact (internal_binary_union_spec hz s t _).mpr (.inr hyt)

private theorem chain_universe_union {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : x ∈ ChainUniverse M hM) :
    InternalUnion M (model_zermelo_of_zf hM) x ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨s, hs, hxs⟩ := hx
  apply chain_universe_supertransitive hM _ (chain_class_self_mem hM hs)
  intro z hz'
  obtain ⟨y, hyx, hzy⟩ := (internal_union_spec hz x z).mp hz'
  exact hs.1 y (hs.1 x hxs y hyx) z hzy

private theorem chain_universe_power {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : x ∈ ChainUniverse M hM) :
    InternalPower M (model_zermelo_of_zf hM) x ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨s, hs, hxs⟩ := hx
  let t := InternalBinaryUnion M hz s (InternalPower M hz s)
  have ht : ChainClass M hM t := chain_class_extend hM hs (fun _ h => h)
  refine ⟨InternalBinaryUnion M hz t (InternalPower M hz t),
    chain_class_extend hM ht (fun _ h => h), ?_⟩
  apply (internal_binary_union_spec hz _ _ _).mpr
  right
  apply (internal_power_spec hz _ _).mpr
  intro z hz'
  apply (internal_binary_union_spec hz _ _ _).mpr
  right
  apply (internal_power_spec hz _ _).mpr
  intro y hyz
  exact hs.1 x hxs y ((internal_power_spec hz x z).mp hz' y hyz)

private theorem chain_universe_zermelo (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    (M.restrict (ChainUniverse M hM)).Models zermeloTheory := by
  apply internal_submodel_zermelo (model_zermelo_of_zf hM) (ChainUniverse M hM)
    (chain_universe_definable M hM ())
    (fun h ht => chain_universe_transitive hM h ht)
    (fun h ht => chain_universe_supertransitive hM h ht)
    (chain_universe_empty hM) (fun _ hx _ hy => chain_universe_pair hM hx hy)
    (fun _ hx => chain_universe_union hM hx) (fun _ hx => chain_universe_power hM hx)
  exact ⟨InternalOmega M (model_zermelo_of_zf hM),
    chain_universe_ordinals hM (internal_omega_ordinal (model_zermelo_of_zf hM)),
    internal_omega_inductive (model_zermelo_of_zf hM)⟩

private theorem chain_universe_tc {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : x ∈ ChainUniverse M hM) : InternalTC M hM x ∈ ChainUniverse M hM := by
  obtain ⟨t, ht, hxt⟩ := hx
  exact chain_universe_supertransitive hM ((internal_tc_spec hM x).2.2 t ht.1 hxt)
    (chain_class_self_mem hM ht)

private theorem chain_universe_chains {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {x : M.α} (hx : InternalChain M x) : x ∈ ChainUniverse M hM := by
  refine ⟨InternalTC M hM x, ⟨(internal_tc_spec hM x).1, ?_⟩, internal_tc_contains hM x⟩
  exact ⟨x, hx, fun _ hy _ => hy⟩

private theorem chain_universe_omits_all_chains {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {C : M.α} (hC : ∀ x, M.mem x C ↔ InternalChain M x) : C ∉ ChainUniverse M hM := by
  rintro ⟨t, ⟨ht, c, hc, hb⟩, hCt⟩
  let hz := model_zermelo_of_zf hM
  have hsc := internal_chain_singleton hz hc
  have hst := ht C hCt _ ((hC _).mpr hsc)
  have hsbound := hb _ hst hsc
  exact internal_tc_no_above hM ((internal_pair_spec hz c c c).mpr (.inl rfl)) hsbound
private theorem submodel_subset_iff {M : MembershipStructure.{u}} {D : Set M.α}
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x y : D) :
    InternalSubset (M.restrict D) x y ↔ InternalSubset M x.val y.val := by
  constructor
  · intro h z hz
    exact h ⟨z, ht hz x.property⟩ hz
  · intro h z hz
    exact h z.val hz

private theorem submodel_transitive_iff {M : MembershipStructure.{u}} {D : Set M.α}
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x : D) :
    InternalTransitive (M.restrict D) x ↔ InternalTransitive M x.val := by
  constructor
  · intro h y hy z hz
    let y' : D := ⟨y, ht hy x.property⟩
    exact (submodel_subset_iff ht y' x).mp (h y' hy) z hz
  · intro h y hy z hz
    exact h y.val hy z.val hz

private theorem submodel_thin_iff {M : MembershipStructure.{u}} {D : Set M.α}
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x : D) :
    InternalThin (M.restrict D) x ↔ InternalThin M x.val := by
  constructor
  · intro h y z hy hz
    exact congrArg Subtype.val (h ⟨y, ht hy x.property⟩ ⟨z, ht hz x.property⟩ hy hz)
  · intro h y z hy hz
    exact Subtype.ext (h y.val z.val hy hz)

private theorem chain_model_chain_iff {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : ChainUniverse M hM) : InternalChain (M.restrict (ChainUniverse M hM)) x ↔
      InternalChain M x.val := by
  have ht := @chain_universe_transitive _ hM
  constructor
  · rintro ⟨t, htrans, hxt, hthin⟩
    refine ⟨t.val, (submodel_transitive_iff ht t).mp htrans, hxt, ?_⟩
    intro y hy
    let y' : ChainUniverse M hM := ⟨y, ht hy t.property⟩
    exact (submodel_thin_iff ht y').mp (hthin y' hy)
  · intro hx
    let t : ChainUniverse M hM := ⟨InternalTC M hM x.val, chain_universe_tc hM x.property⟩
    refine ⟨t, (submodel_transitive_iff ht t).mpr (internal_tc_spec hM x.val).1,
      internal_tc_contains hM x.val, ?_⟩
    intro y hy
    exact (submodel_thin_iff ht y).mpr (internal_chain_thin (internal_chain_tc hM hx hy))

private theorem chain_model_not_replacement (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    ¬(M.restrict (ChainUniverse M hM)).Models replacementTheory := by
  intro hr
  have hz := chain_universe_zermelo M hM
  have hzF : (M.restrict (ChainUniverse M hM)).Models zfTheory :=
    ⟨hz.1, fun σ hσ => hσ.elim (hz.2 σ) (hr.2 σ)⟩
  obtain ⟨C, hC⟩ := internal_set_of_chains hzF
  have hC' : ∀ x, M.mem x C.val ↔ InternalChain M x := by
    intro x
    constructor
    · intro hx
      let x' : ChainUniverse M hM := ⟨x, chain_universe_transitive hM hx C.property⟩
      exact (chain_model_chain_iff hM x').mp ((hC x').mp hx)
    · intro hx
      let x' : ChainUniverse M hM := ⟨x, chain_universe_chains hM hx⟩
      exact (hC x').mpr ((chain_model_chain_iff hM x').mpr hx)
  exact chain_universe_omits_all_chains hM hC' C.property

private theorem omega_not_chain {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory) :
    ¬InternalChain M (InternalOmega M hM) := by
  intro h
  let e := InternalEmpty M hM
  let s := InternalSuccessor M hM e
  have he := (internal_omega_inductive hM).1
  have hs := (internal_omega_inductive hM).2 e he
  have heq : e = s := internal_chain_thin h e s he hs
  have hem : M.mem e s := (internal_successor_spec hM e e).mpr (.inr rfl)
  rw [← heq] at hem
  exact internal_empty_spec hM e hem

private theorem encoded_not_chain {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {a : M.α} (ha : ¬InternalChain M a) (x : M.α) :
    ¬InternalChain M (InternalEncode M hM a x) := by
  intro hx
  exact ha (internal_chain_tc hM hx (internal_seed_in_tc_encode hM a x))

private theorem encoded_tc_in_chain_universe {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {a x : M.α} (ha : a ∈ ChainUniverse M hM) (hna : ¬InternalChain M a) :
    InternalEncode M hM a x ∈ ChainUniverse M hM := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨t, ht, hat⟩ := ha
  obtain ⟨B, hB⟩ := zf_image hM (f := InternalEncode M hM a)
    (internal_encode_definable M hM a) (InternalTC M hM x)
  let s := InternalBinaryUnion M hz t B
  have hs_trans : InternalTransitive M s := by
    intro y hy z hz'
    rw [internal_binary_union_spec] at hy ⊢
    rcases hy with hyt | hyB
    · exact .inl (ht.1 y hyt z hz')
    · obtain ⟨v, hv, hvy⟩ := (hB y).mp hyB
      by_cases he : v = InternalEmpty M hz
      · subst v
        rw [internal_encode_empty] at hvy
        rw [← hvy] at hz'
        exact .inl (ht.1 a hat z hz')
      · rw [← hvy, internal_encode_members hM a v he] at hz'
        obtain ⟨w, hw, hwz⟩ := hz'
        exact .inr ((hB z).mpr ⟨w, (internal_tc_spec hM x).1 v hv w hw, hwz⟩)
  have hs_bound : ChainBounded M hM s := by
    obtain ⟨c, hc, hb⟩ := ht.2
    refine ⟨c, hc, ?_⟩
    intro y hy hyc
    rcases (internal_binary_union_spec hz t B y).mp hy with hyt | hyB
    · exact hb y hyt hyc
    · obtain ⟨v, hv, hvy⟩ := (hB y).mp hyB
      exact False.elim (encoded_not_chain hM hna v (hvy ▸ hyc))
  refine ⟨s, ⟨hs_trans, hs_bound⟩, ?_⟩
  exact (internal_binary_union_spec hz t B _).mpr (.inr ((hB _).mpr
    ⟨x, internal_tc_contains hM x, rfl⟩))

private theorem omega_encode_mem_chain_universe {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (x : M.α) :
    InternalEncode M hM (InternalOmega M (model_zermelo_of_zf hM)) x ∈ ChainUniverse M hM :=
  encoded_tc_in_chain_universe hM
    (chain_universe_ordinals hM (internal_omega_ordinal (model_zermelo_of_zf hM)))
    (omega_not_chain (model_zermelo_of_zf hM))

private theorem internal_encoded_graph_mem {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    {a x : M.α} (ha : a ∈ ChainUniverse M hM) (hna : ¬InternalChain M a)
    (hx : x ∈ ChainUniverse M hM) :
    ∃ g, g ∈ ChainUniverse M hM ∧ ∀ p, M.mem p g ↔ ∃ y, M.mem y x ∧
      p = InternalOrderedPair M (model_zermelo_of_zf hM) y (InternalEncode M hM a y) := by
  let hz := model_zermelo_of_zf hM
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨s, hs, has⟩ := ha
  have htc := chain_class_union hM ht hs
  let u := InternalBinaryUnion M hz t s
  obtain ⟨B, hB⟩ := zf_image hM (f := InternalEncode M hM a)
    (internal_encode_definable M hM a) u
  let v := InternalBinaryUnion M hz u B
  have hvc : ChainClass M hM v := by
    refine ⟨?_, ?_⟩
    · intro y hy z hzy
      rcases (internal_binary_union_spec hz u B y).mp hy with hyu | hyB
      · exact (internal_binary_union_spec hz u B z).mpr (.inl (htc.1 y hyu z hzy))
      · obtain ⟨w, hw, hwy⟩ := (hB y).mp hyB
        by_cases he : w = InternalEmpty M hz
        · subst w
          rw [internal_encode_empty] at hwy
          have hau : M.mem a u := (internal_binary_union_spec hz t s a).mpr (.inr has)
          exact (internal_binary_union_spec hz u B z).mpr (.inl (htc.1 a hau z (hwy ▸ hzy)))
        · rw [← hwy, internal_encode_members hM a w he] at hzy
          obtain ⟨r, hrw, hrz⟩ := hzy
          exact (internal_binary_union_spec hz u B z).mpr (.inr
            ((hB z).mpr ⟨r, htc.1 w hw r hrw, hrz⟩))
    · obtain ⟨c, hc, hb⟩ := htc.2
      refine ⟨c, hc, ?_⟩
      intro y hy hyc
      rcases (internal_binary_union_spec hz u B y).mp hy with hyu | hyB
      · exact hb y hyu hyc
      · obtain ⟨w, hw, hwy⟩ := (hB y).mp hyB
        exact False.elim (encoded_not_chain hM hna w (hwy ▸ hyc))
  obtain ⟨g, hg⟩ := zf_graph hM (f := InternalEncode M hM a) (internal_encode_definable M hM a) x
  have hpow1 : InternalPower M hz v ∈ ChainUniverse M hM :=
    chain_universe_power hM (chain_class_self_mem hM hvc)
  have hpow2 := chain_universe_power hM hpow1
  have hgsub : InternalSubset M g (InternalPower M hz (InternalPower M hz v)) := by
    intro p hp
    obtain ⟨y, hyx, rfl⟩ := (hg p).mp hp
    apply (internal_power_spec hz _ _).mpr
    intro z hz'
    change M.mem z (InternalPair M hz (InternalPair M hz y y)
      (InternalPair M hz y (InternalEncode M hM a y))) at hz'
    have hyu : M.mem y u := (internal_binary_union_spec hz t s y).mpr (.inl (ht.1 x hxt y hyx))
    have hyv : M.mem y v := (internal_binary_union_spec hz u B y).mpr (.inl hyu)
    have heyv : M.mem (InternalEncode M hM a y) v :=
      (internal_binary_union_spec hz u B _).mpr (.inr ((hB _).mpr ⟨y, hyu, rfl⟩))
    rcases (internal_pair_spec hz _ _ z).mp hz' with rfl | rfl
    · apply (internal_power_spec hz _ _).mpr
      intro r hr
      have hre := ((internal_pair_spec hz y y r).mp hr).elim id id
      exact hre ▸ hyv
    · apply (internal_power_spec hz _ _).mpr
      intro r hr
      rcases (internal_pair_spec hz y (InternalEncode M hM a y) r).mp hr with rfl | rfl
      · exact hyv
      · exact heyv
  exact ⟨g, chain_universe_supertransitive hM hgsub hpow2, hg⟩

private def InternalTower (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) (a x : M.α) : Prop :=
  ∃ t, M.mem x t ∧ ∀ y, M.mem y t →
    y = a ∨ (y ≠ InternalEmpty M hM ∧ ∀ z, M.mem z y → M.mem z t)

private theorem internal_tower_definable (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    (a : M.α) {α : Type} (i : α) : M.Definable (fun v => InternalTower M hM a (v i)) := by
  apply M.definable_exists_term
  apply M.definable_and (M.definable_mem (Sum.inl i) (Sum.inr ()))
  apply M.definable_forall_term
  apply M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inr ())))
  apply M.definable_or (M.term_eq (M.term_var (Sum.inr ())) (M.term_param a))
  apply M.definable_and
    (M.definable_not (M.term_eq (M.term_var (Sum.inr ())) (M.term_param (InternalEmpty M hM))))
  apply M.definable_forall_term
  exact M.definable_imp (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inr ())))
    (M.definable_mem (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))

private theorem internal_encode_tower_container {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) :
    M.mem (InternalEncode M hM a x) (InternalEncode M hM a (InternalTC M hM x)) ∧
      ∀ y, M.mem y (InternalEncode M hM a (InternalTC M hM x)) →
        y = a ∨ (y ≠ InternalEmpty M (model_zermelo_of_zf hM) ∧
          ∀ z, M.mem z y → M.mem z (InternalEncode M hM a (InternalTC M hM x))) := by
  let hz := model_zermelo_of_zf hM
  have htcne : InternalTC M hM x ≠ InternalEmpty M hz := by
    intro he
    have hx := internal_tc_contains hM x
    rw [he] at hx
    exact internal_empty_spec hz x hx
  constructor
  · exact (internal_encode_members hM a _ htcne _).mpr ⟨x, internal_tc_contains hM x, rfl⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := (internal_encode_members hM a _ htcne y).mp hy
    by_cases he : v = InternalEmpty M hz
    · left
      rw [he, internal_encode_empty]
    · right
      constructor
      · intro henc
        obtain ⟨w, hw⟩ := internal_nonempty hz he
        have hm := (internal_encode_members hM a v he _).mpr ⟨w, hw, rfl⟩
        rw [henc] at hm
        exact internal_empty_spec hz _ hm
      · intro z hz'
        obtain ⟨w, hw, rfl⟩ := (internal_encode_members hM a v he z).mp hz'
        exact (internal_encode_members hM a _ htcne _).mpr
          ⟨w, (internal_tc_spec hM x).1 v hv w hw, rfl⟩

private theorem internal_tower_iff_range {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a x : M.α) : InternalTower M (model_zermelo_of_zf hM) a x ↔
      ∃ y, InternalEncode M hM a y = x := by
  let hz := model_zermelo_of_zf hM
  constructor
  · rintro ⟨t, hxt, ht⟩
    have hd : UnaryDefinable M (fun x => M.mem x t → ∃ y, InternalEncode M hM a y = x) := by
      apply M.definable_imp (M.term_mem (M.term_var ()) (M.term_param t))
      apply M.definable_exists_term
      apply M.term_eq _ (M.term_var (Sum.inl ()))
      exact M.term_comp (g := fun v _ => v (Sum.inr ())) (internal_encode_definable M hM a)
        (fun _ => M.term_var (Sum.inr ()))
    apply zermelo_induction hz hd _ x hxt
    intro z ih hzt
    rcases ht z hzt with he | ⟨hne, hc⟩
    · exact ⟨InternalEmpty M hz, (internal_encode_empty hM a).trans he.symm⟩
    · have hrel : BinaryDefinable M (fun w y => InternalEncode M hM a y = w) := by
        apply M.term_eq _ (M.term_var 0)
        exact M.term_comp (g := fun v _ => v 1) (internal_encode_definable M hM a) (fun _ => M.term_var 1)
      have hh : ∀ w, M.mem w z → ∃! y, InternalEncode M hM a y = w := by
        intro w hw
        obtain ⟨y, hy⟩ := ih w hw (hc w hw)
        exact ⟨y, hy, fun y' hy' => internal_encode_injective hM a (hy'.trans hy.symm)⟩
      obtain ⟨b, hb⟩ := zf_replace hM hrel z hh
      have hbne : b ≠ InternalEmpty M hz := by
        obtain ⟨w, hw⟩ := internal_nonempty hz hne
        obtain ⟨y, hy⟩ := ih w hw (hc w hw)
        have hym := (hb y).mpr ⟨w, hw, hy⟩
        intro he
        rw [he] at hym
        exact internal_empty_spec hz y hym
      refine ⟨b, zermelo_extensionality hz (fun w => ?_)⟩
      rw [internal_encode_members hM a b hbne]
      constructor
      · rintro ⟨y, hyb, hyw⟩
        obtain ⟨v, hv, hyv⟩ := (hb y).mp hyb
        exact hyv.symm.trans hyw ▸ hv
      · intro hw
        obtain ⟨y, hy⟩ := ih w hw (hc w hw)
        exact ⟨y, (hb y).mpr ⟨w, hw, hy⟩, hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨InternalEncode M hM a (InternalTC M hM y), internal_encode_tower_container hM a y⟩

private theorem submodel_empty_eq {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) :
    (InternalEmpty (M.restrict D) hN).val = InternalEmpty M hM := by
  apply zermelo_extensionality hM
  intro z
  apply iff_of_false _ (internal_empty_spec hM z)
  intro hz
  exact internal_empty_spec hN ⟨z, ht hz (InternalEmpty (M.restrict D) hN).property⟩ hz

private theorem chain_model_tower_iff {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (ha : ¬InternalChain M a.val) (x : ChainUniverse M hM) :
    InternalTower (M.restrict (ChainUniverse M hM)) (chain_universe_zermelo M hM) a x ↔
      ∃ y, InternalEncode M hM a.val y = x.val := by
  let hz := model_zermelo_of_zf hM
  let hN := chain_universe_zermelo M hM
  have he := submodel_empty_eq hz hN (fun h ht => chain_universe_transitive hM h ht)
  constructor
  · rintro ⟨t, hxt, ht⟩
    apply (internal_tower_iff_range hM a.val x.val).mp
    refine ⟨t.val, hxt, ?_⟩
    intro y hy
    let y' : ChainUniverse M hM := ⟨y, chain_universe_transitive hM hy t.property⟩
    rcases ht y' hy with hya | ⟨hyne, hc⟩
    · exact .inl (congrArg Subtype.val hya)
    · right
      constructor
      · intro hye
        exact hyne (Subtype.ext (hye.trans he.symm))
      · intro z hz'
        exact hc ⟨z, chain_universe_transitive hM hz' y'.property⟩ hz'
  · rintro ⟨y, hy⟩
    let t : ChainUniverse M hM := ⟨InternalEncode M hM a.val (InternalTC M hM y),
      encoded_tc_in_chain_universe hM a.property ha⟩
    obtain ⟨hyt, ht⟩ := internal_encode_tower_container hM a.val y
    refine ⟨t, ?_, ?_⟩
    · change M.mem x.val t.val
      rw [← hy]
      exact hyt
    · intro z hz'
      rcases ht z.val hz' with hza | ⟨hzne, hc⟩
      · exact .inl (Subtype.ext hza)
      · refine .inr ⟨?_, fun w hw => hc w.val hw⟩
        intro hze
        exact hzne ((congrArg Subtype.val hze).trans he)
private theorem submodel_pair_eq {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x y : D) :
    (InternalPair (M.restrict D) hN x y).val = InternalPair M hM x.val y.val := by
  apply zermelo_extensionality hM
  intro z
  rw [internal_pair_spec]
  constructor
  · intro hz
    let z' : D := ⟨z, ht hz (InternalPair (M.restrict D) hN x y).property⟩
    rcases (internal_pair_spec hN x y z').mp hz with he | he
    · exact .inl (congrArg Subtype.val he)
    · exact .inr (congrArg Subtype.val he)
  · rintro (rfl | rfl)
    · exact (internal_pair_spec hN x y x).mpr (.inl rfl)
    · exact (internal_pair_spec hN x y y).mpr (.inr rfl)

private theorem submodel_ordered_pair_eq {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x y : D) :
    (InternalOrderedPair (M.restrict D) hN x y).val = InternalOrderedPair M hM x.val y.val := by
  unfold InternalOrderedPair
  rw [submodel_pair_eq hM hN ht, submodel_pair_eq hM hN ht, submodel_pair_eq hM hN ht]

private theorem submodel_graph_value_iff {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (f x y : D) :
    InternalGraphValue (M.restrict D) hN f x y ↔ InternalGraphValue M hM f.val x.val y.val := by
  change M.mem (InternalOrderedPair (M.restrict D) hN x y).val f.val ↔ _
  rw [submodel_ordered_pair_eq hM hN ht]
  rfl

private theorem internal_pair_mem_components {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D)
    {x y : M.α} (hp : InternalOrderedPair M hM x y ∈ D) : x ∈ D ∧ y ∈ D := by
  have hpair : InternalPair M hM x y ∈ D := ht
    ((internal_pair_spec hM _ _ _).mpr (.inr rfl)) hp
  exact ⟨ht ((internal_pair_spec hM _ _ _).mpr (.inl rfl)) hpair,
    ht ((internal_pair_spec hM _ _ _).mpr (.inr rfl)) hpair⟩

private theorem submodel_function_iff {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (f d : D) :
    InternalFunction (M.restrict D) hN f d ↔ InternalFunction M hM f.val d.val := by
  constructor
  · intro hf
    constructor
    · intro x hx
      let x' : D := ⟨x, ht hx d.property⟩
      obtain ⟨y, hy, hu⟩ := hf.1 x' hx
      refine ⟨y.val, (submodel_graph_value_iff hM hN ht f x' y).mp hy, ?_⟩
      intro z hz
      have hzD : z ∈ D := (internal_pair_mem_components hM ht (ht hz f.property)).2
      let z' : D := ⟨z, hzD⟩
      exact congrArg Subtype.val (hu z' ((submodel_graph_value_iff hM hN ht f x' z').mpr hz))
    · intro p hp
      let p' : D := ⟨p, ht hp f.property⟩
      obtain ⟨x, y, hx, he⟩ := hf.2 p' hp
      exact ⟨x.val, y.val, hx, (congrArg Subtype.val he).trans (submodel_ordered_pair_eq hM hN ht x y)⟩
  · intro hf
    constructor
    · intro x hx
      obtain ⟨y, hy, hu⟩ := hf.1 x.val hx
      let y' : D := ⟨y, (internal_pair_mem_components hM ht (ht hy f.property)).2⟩
      exact ⟨y', (submodel_graph_value_iff hM hN ht f x y').mpr hy,
        fun z hz => Subtype.ext (hu z.val ((submodel_graph_value_iff hM hN ht f x z).mp hz))⟩
    · intro p hp
      obtain ⟨x, y, hx, he⟩ := hf.2 p.val hp
      have hxy := internal_pair_mem_components hM ht (he ▸ p.property)
      let x' : D := ⟨x, hxy.1⟩
      let y' : D := ⟨y, hxy.2⟩
      exact ⟨x', y', hx, Subtype.ext (he.trans (submodel_ordered_pair_eq hM hN ht x' y').symm)⟩

private theorem submodel_image_iff {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (f x b : D) :
    InternalImage (M.restrict D) hN f x b ↔ InternalImage M hM f.val x.val b.val := by
  constructor
  · intro hb z
    constructor
    · intro hz
      let z' : D := ⟨z, ht hz b.property⟩
      obtain ⟨y, hy, hyz⟩ := (hb z').mp hz
      exact ⟨y.val, hy, (submodel_graph_value_iff hM hN ht f y z').mp hyz⟩
    · rintro ⟨y, hy, hyz⟩
      let y' : D := ⟨y, ht hy x.property⟩
      let z' : D := ⟨z, (internal_pair_mem_components hM ht (ht hyz f.property)).2⟩
      exact (hb z').mpr ⟨y', hy, (submodel_graph_value_iff hM hN ht f y' z').mpr hyz⟩
  · intro hb z
    constructor
    · intro hz
      obtain ⟨y, hy, hyz⟩ := (hb z.val).mp hz
      let y' : D := ⟨y, ht hy x.property⟩
      exact ⟨y', hy, (submodel_graph_value_iff hM hN ht f y' z).mpr hyz⟩
    · rintro ⟨y, hy, hyz⟩
      exact (hb z.val).mpr ⟨y.val, hy, (submodel_graph_value_iff hM hN ht f y z).mp hyz⟩

private theorem submodel_seed_step_eq {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (a x b : D) :
    (SeedStep (M.restrict D) hN a x b).val = SeedStep M hM a.val x.val b.val := by
  classical
  have he := submodel_empty_eq hM hN ht
  have hxe : x = InternalEmpty (M.restrict D) hN ↔ x.val = InternalEmpty M hM := by
    rw [Subtype.ext_iff, he]
  by_cases hx : x = InternalEmpty (M.restrict D) hN
  · simp only [SeedStep, hx, he, ↓reduceIte]
  · simp only [SeedStep, hx, ↓reduceIte, mt hxe.mpr hx]

private theorem submodel_recursion_forward {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (a f d : D)
    (hf : InternalRecursionGraph (M.restrict D) hN (SeedStep (M.restrict D) hN a) f d) :
    InternalRecursionGraph M hM (SeedStep M hM a.val) f.val d.val := by
  refine ⟨(submodel_transitive_iff ht d).mp hf.1,
    (submodel_function_iff hM hN ht f d).mp hf.2.1, ?_⟩
  intro x y hx hy
  let x' : D := ⟨x, ht hx d.property⟩
  let y' : D := ⟨y, (internal_pair_mem_components hM ht (ht hy f.property)).2⟩
  obtain ⟨b, hb, he⟩ := hf.2.2 x' y' hx ((submodel_graph_value_iff hM hN ht f x' y').mpr hy)
  exact ⟨b.val, (submodel_image_iff hM hN ht f x' b).mp hb,
    (congrArg Subtype.val he).trans (submodel_seed_step_eq hM hN ht a x' b)⟩
private theorem internal_graph_is_function {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {g x : M.α} {f : M.α → M.α}
    (hg : ∀ p, M.mem p g ↔ ∃ y, M.mem y x ∧ p = InternalOrderedPair M hM y (f y)) :
    InternalFunction M hM g x := by
  constructor
  · intro y hy
    refine ⟨f y, (hg _).mpr ⟨y, hy, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨w, hw, he⟩ := (hg _).mp hz
    obtain ⟨rfl, rfl⟩ := internal_ordered_pair_inj hM he
    rfl
  · intro p hp
    obtain ⟨y, hy, he⟩ := (hg p).mp hp
    exact ⟨y, f y, hy, he⟩

private theorem internal_encode_graph_value {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {g d : M.α} {f : M.α → M.α}
    (hg : ∀ p, M.mem p g ↔ ∃ y, M.mem y d ∧ p = InternalOrderedPair M hM y (f y))
    (x y : M.α) : InternalGraphValue M hM g x y ↔ M.mem x d ∧ y = f x := by
  rw [InternalGraphValue, hg]
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨rfl, rfl⟩ := internal_ordered_pair_inj hM he
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

private theorem chain_model_recursive_encode {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (ha : ¬InternalChain M a.val) (x y : ChainUniverse M hM) :
    InternalRecursiveValue (M.restrict (ChainUniverse M hM)) (chain_universe_zermelo M hM)
      (SeedStep (M.restrict (ChainUniverse M hM)) (chain_universe_zermelo M hM) a) x y ↔
        InternalEncode M hM a.val x.val = y.val := by
  let hz := model_zermelo_of_zf hM
  let N := M.restrict (ChainUniverse M hM)
  let hN := chain_universe_zermelo M hM
  have ht := @chain_universe_transitive _ hM
  constructor
  · rintro ⟨f, d, hf, hxd, hxy⟩
    have hf' := submodel_recursion_forward hz hN ht a f d hf
    have hy' : InternalRecursiveValue M hz (SeedStep M hz a.val) x.val y.val :=
      ⟨f.val, d.val, hf', hxd, (submodel_graph_value_iff hz hN ht f x y).mp hxy⟩
    exact internal_recursive_value_unique hz (internal_recursor_spec hM _ _ x.val) hy'
  · intro he
    let d : ChainUniverse M hM := ⟨InternalTC M hM x.val, chain_universe_tc hM x.property⟩
    obtain ⟨g, hgD, hg⟩ := internal_encoded_graph_mem hM a.property ha d.property
    let f : ChainUniverse M hM := ⟨g, hgD⟩
    have hfun := internal_graph_is_function hz hg
    have hf : InternalRecursionGraph N hN (SeedStep N hN a) f d := by
      refine ⟨(submodel_transitive_iff ht d).mpr (internal_tc_spec hM x.val).1,
        (submodel_function_iff hz hN ht f d).mpr hfun, ?_⟩
      intro v w hv hw
      have hval := (submodel_graph_value_iff hz hN ht f v w).mp hw
      have hwenc := (internal_encode_graph_value hz hg v.val w.val).mp hval
      obtain ⟨b, hb, hbD⟩ : ∃ b, InternalImage M hz g v.val b ∧ b ∈ ChainUniverse M hM := by
        by_cases hv0 : v.val = InternalEmpty M hz
        · refine ⟨InternalEmpty M hz, ?_, chain_universe_empty hM⟩
          intro z
          apply iff_of_false (internal_empty_spec hz z)
          rintro ⟨r, hr, _⟩
          exact internal_empty_spec hz r (hv0 ▸ hr)
        · refine ⟨InternalEncode M hM a.val v.val, ?_, encoded_tc_in_chain_universe hM a.property ha⟩
          intro z
          rw [internal_encode_members hM a.val v.val hv0]
          apply exists_congr
          intro r
          apply and_congr_right
          intro hr
          rw [internal_encode_graph_value hz hg]
          exact ⟨fun he => ⟨(internal_tc_spec hM x.val).1 v.val hv r hr, he.symm⟩,
            fun h => h.2.symm⟩
      let b' : ChainUniverse M hM := ⟨b, hbD⟩
      refine ⟨b', (submodel_image_iff hz hN ht f v b').mpr hb, ?_⟩
      apply Subtype.ext
      rw [submodel_seed_step_eq hz hN ht]
      by_cases hv0 : v.val = InternalEmpty M hz
      · rw [SeedStep, ite_eq_left hv0, hwenc.2, hv0, internal_encode_empty]
      · have hbenc : b = InternalEncode M hM a.val v.val := by
          apply zermelo_extensionality hz
          intro z
          rw [hb z, internal_encode_members hM a.val v.val hv0]
          apply exists_congr
          intro r
          apply and_congr_right
          intro hr
          rw [internal_encode_graph_value hz hg]
          exact ⟨fun h => h.2.symm, fun h => ⟨(internal_tc_spec hM x.val).1 v.val hv r hr, h.symm⟩⟩
        rw [SeedStep, ite_eq_right hv0]
        exact hwenc.2.trans hbenc.symm
    refine ⟨f, d, hf, internal_tc_contains hM x.val, ?_⟩
    apply (submodel_graph_value_iff hz hN ht f x y).mpr
    exact (internal_encode_graph_value hz hg x.val y.val).mpr ⟨internal_tc_contains hM x.val, he.symm⟩

private theorem chain_model_encode_definable {M : MembershipStructure.{u}} (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (ha : ¬InternalChain M a.val) :
    BinaryDefinable (M.restrict (ChainUniverse M hM)) (fun x y => InternalEncode M hM a.val x.val = y.val) := by
  let N := M.restrict (ChainUniverse M hM)
  let hN := chain_universe_zermelo M hM
  have h := internal_recursive_value_definable N hN (SeedStep N hN a)
    (seed_step_definable N hN a) (0 : Fin 2) 1
  have heq : (fun v : Fin 2 → N.α => InternalRecursiveValue N hN (SeedStep N hN a) (v 0) (v 1)) =
      (fun v => InternalEncode M hM a.val (v 0).val = (v 1).val) := by
    funext v
    exact propext (chain_model_recursive_encode hM a ha (v 0) (v 1))
  change N.Definable _
  rw [← heq]
  exact h

private theorem inclusion_interpretation (M : MembershipStructure.{u}) (D : Set M.α)
    (hD : Set.univ.Definable setMembershipLanguage {v : Fin 1 → M | v 0 ∈ D}) :
    (inclusionCoding M D).IsInterpretation := by
  have hd {α : Type} (i : α) : M.Definable (fun v => v i ∈ D) :=
    M.definable_reindex hD (fun _ => i)
  refine ⟨fun x => ⟨⟨fun _ => x.val, x.property⟩, rfl⟩, hd 0, ?_, ?_⟩
  · have h := M.definable_and (hd ((0 : Fin 2), (0 : Fin 1)))
      (M.definable_and (hd (1, 0)) (M.definable_eq (0, 0) (1, 0)))
    have heq : (fun v : Fin 2 × Fin 1 → M.α => v (0, 0) ∈ D ∧ v (1, 0) ∈ D ∧
        v (0, 0) = v (1, 0)) = (inclusionCoding M D).Equality := by
      funext v
      apply propext
      exact ⟨fun ⟨h0, h1, he⟩ => ⟨h0, h1, Subtype.ext he⟩,
        fun ⟨h0, h1, he⟩ => ⟨h0, h1, congrArg Subtype.val he⟩⟩
    rw [← heq]
    exact h
  · have h := M.definable_and (hd ((0 : Fin 2), (0 : Fin 1)))
      (M.definable_and (hd (1, 0)) (M.definable_mem (0, 0) (1, 0)))
    have heq : (fun v : Fin 2 × Fin 1 → M.α => v (0, 0) ∈ D ∧ v (1, 0) ∈ D ∧
        M.mem (v (0, 0)) (v (1, 0))) = (inclusionCoding M D).Membership := by
      funext v
      apply propext
      exact ⟨fun ⟨h0, h1, he⟩ => ⟨h0, h1, he⟩, fun ⟨h0, h1, he⟩ => ⟨h0, h1, he⟩⟩
    rw [← heq]
    exact h

private noncomputable abbrev encodingCoding (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (_ha : ¬InternalChain M a.val) :
    ModelCoding (M.restrict (ChainUniverse M hM)) M where
  arity := 1
  domain v := ∃ x, InternalEncode M hM a.val x = (v 0).val
  decode v := v.property.choose

private theorem encoding_decode_spec (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (ha : ¬InternalChain M a.val)
    (v : {v // (encodingCoding M hM a ha).domain v}) :
    InternalEncode M hM a.val ((encodingCoding M hM a ha).decode v) = (v.val 0).val :=
  v.property.choose_spec

private theorem encoding_interpretation (M : MembershipStructure.{u}) (hM : M.Models zfTheory)
    (a : ChainUniverse M hM) (ha : ¬InternalChain M a.val) :
    (encodingCoding M hM a ha).IsInterpretation := by
  let N := M.restrict (ChainUniverse M hM)
  let hN := chain_universe_zermelo M hM
  let J := encodingCoding M hM a ha
  have hd {α : Type} (i : α) : N.Definable (fun v => ∃ x, InternalEncode M hM a.val x = (v i).val) := by
    have hh := internal_tower_definable N hN a i
    have heq : (fun v : α → N.α => InternalTower N hN a (v i)) =
        (fun v => ∃ x, InternalEncode M hM a.val x = (v i).val) := by
      funext v
      exact propext (chain_model_tower_iff hM a ha (v i))
    rwa [heq] at hh
  refine ⟨?_, hd 0, ?_, ?_⟩
  · intro x
    let ex : N.α := ⟨InternalEncode M hM a.val x, encoded_tc_in_chain_universe hM a.property ha⟩
    let v : {v // J.domain v} := ⟨fun _ => ex, x, rfl⟩
    refine ⟨v, internal_encode_injective hM a.val ?_⟩
    exact encoding_decode_spec M hM a ha v
  · have h := N.definable_and (hd ((0 : Fin 2), (0 : Fin 1)))
      (N.definable_and (hd (1, 0)) (N.definable_eq (0, 0) (1, 0)))
    have heq : (fun v : Fin 2 × Fin 1 → N.α =>
        (∃ x, InternalEncode M hM a.val x = (v (0, 0)).val) ∧
        (∃ x, InternalEncode M hM a.val x = (v (1, 0)).val) ∧ v (0, 0) = v (1, 0)) = J.Equality := by
      funext v
      apply propext
      constructor
      · rintro ⟨h0, h1, he⟩
        refine ⟨h0, h1, internal_encode_injective hM a.val ?_⟩
        rw [encoding_decode_spec, encoding_decode_spec]
        exact congrArg Subtype.val he
      · rintro ⟨h0, h1, he⟩
        refine ⟨h0, h1, Subtype.ext ?_⟩
        rw [← encoding_decode_spec M hM a ha ⟨fun i => v (0, i), h0⟩,
          ← encoding_decode_spec M hM a ha ⟨fun i => v (1, i), h1⟩, he]
    rw [← heq]
    exact h
  · have h := N.definable_and (hd ((0 : Fin 2), (0 : Fin 1)))
      (N.definable_and (hd (1, 0)) (N.definable_mem (0, 0) (1, 0)))
    have heq : (fun v : Fin 2 × Fin 1 → N.α =>
        (∃ x, InternalEncode M hM a.val x = (v (0, 0)).val) ∧
        (∃ x, InternalEncode M hM a.val x = (v (1, 0)).val) ∧ N.mem (v (0, 0)) (v (1, 0))) = J.Membership := by
      funext v
      apply propext
      constructor
      · rintro ⟨h0, h1, he⟩
        refine ⟨h0, h1, (internal_encode_membership hM a.val _ _).mp ?_⟩
        rw [encoding_decode_spec, encoding_decode_spec]
        exact he
      · rintro ⟨h0, h1, he⟩
        refine ⟨h0, h1, ?_⟩
        have hm := (internal_encode_membership hM a.val _ _).mpr he
        rw [encoding_decode_spec, encoding_decode_spec] at hm
        exact hm
    rw [← heq]
    exact h

private theorem chain_model_biInterpretable (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    M.BiInterpretable (M.restrict (ChainUniverse M hM)) := by
  let D := ChainUniverse M hM
  let N := M.restrict D
  let a : D := ⟨InternalOmega M (model_zermelo_of_zf hM),
    chain_universe_ordinals hM (internal_omega_ordinal (model_zermelo_of_zf hM))⟩
  have ha : ¬InternalChain M a.val := omega_not_chain (model_zermelo_of_zf hM)
  let I := inclusionCoding M D
  let J := encodingCoding M hM a ha
  refine ⟨I, J, inclusion_interpretation M D (M.definable_reindex (chain_universe_definable M hM ()) (fun _ => 0)),
    encoding_interpretation M hM a ha, ?_, ?_⟩
  · have h : M.Definable (fun v : Unit ⊕ (Fin 1 × Fin 1) → M.α =>
        InternalEncode M hM a.val (v (.inl ())) = v (.inr (0, 0))) := by
      apply M.term_eq _ (M.term_var (Sum.inr (0, 0)))
      exact M.term_comp (g := fun v _ => v (Sum.inl ())) (internal_encode_definable M hM a.val)
        (fun _ => M.term_var (Sum.inl ()))
    have heq : (fun v : Unit ⊕ (Fin 1 × Fin 1) → M.α =>
        InternalEncode M hM a.val (v (.inl ())) = v (.inr (0, 0))) = I.RoundTrip J := by
      funext v
      apply propext
      constructor
      · intro hv
        have hd : ∀ j : Fin 1, v (.inr (j, 0)) ∈ D := by
          intro j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj, ← hv]
          exact encoded_tc_in_chain_universe hM a.property ha
        refine ⟨hd, ⟨v (.inl ()), hv⟩, internal_encode_injective hM a.val ?_⟩
        exact (encoding_decode_spec M hM a ha _).trans hv.symm
      · rintro ⟨hd, hd', he⟩
        have hs := encoding_decode_spec M hM a ha
          ⟨fun j => I.decode ⟨fun i => v (.inr (j, i)), hd j⟩, hd'⟩
        rw [he] at hs
        exact hs
    rw [← heq]
    exact h
  · have h := N.definable_reindex (chain_model_encode_definable hM a ha)
      (fun i : Fin 2 => if i = 0 then Sum.inl () else Sum.inr ((0 : Fin 1), (0 : Fin 1)))
    have heq : (fun v : Unit ⊕ (Fin 1 × Fin 1) → N.α =>
        InternalEncode M hM a.val (v (.inl ())).val = (v (.inr (0, 0))).val) = J.RoundTrip I := by
      funext v
      apply propext
      constructor
      · intro hv
        have hd : ∀ j : Fin 1, J.domain (fun i => v (.inr (j, i))) := by
          intro j
          have hj : j = 0 := Subsingleton.elim _ _
          rw [hj]
          exact ⟨(v (.inl ())).val, hv⟩
        have he : J.decode ⟨fun i => v (.inr (0, i)), hd 0⟩ = (v (.inl ())).val :=
          internal_encode_injective hM a.val ((encoding_decode_spec M hM a ha _).trans hv.symm)
        refine ⟨hd, ?_, ?_⟩
        · change J.decode ⟨fun i => v (.inr (0, i)), hd 0⟩ ∈ D
          rw [he]
          exact (v (.inl ())).property
        · exact Subtype.ext he
      · rintro ⟨hd, hd', he⟩
        have hs := encoding_decode_spec M hM a ha ⟨fun i => v (.inr (0, i)), hd 0⟩
        have hev : J.decode ⟨fun i => v (.inr (0, i)), hd 0⟩ = (v (.inl ())).val :=
          congrArg Subtype.val he
        rw [hev] at hs
        exact hs
    rw [← heq]
    exact h
private theorem all_models_inner_biinterpretation (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    ∃ D : Set M.α, M.Definable (fun v : Fin 1 → M.α => v 0 ∈ D) ∧
      (inclusionCoding M D).IsInterpretation ∧
      M.IsTransitiveClass D ∧ (∀ x, M.IsInternalOrdinal x → x ∈ D) ∧
      (M.restrict D).Models zermeloTheory ∧ ¬(M.restrict D).Models replacementTheory ∧
        M.BiInterpretable (M.restrict D) := by
  refine ⟨ChainUniverse M hM, chain_universe_definable M hM 0,
    inclusion_interpretation M _ (M.definable_reindex (chain_universe_definable M hM ()) (fun _ => 0)),
    ?_, ?_, chain_universe_zermelo M hM,
    chain_model_not_replacement M hM, chain_model_biInterpretable M hM⟩
  · exact fun x y hxy hy => chain_universe_transitive hM hxy hy
  · exact fun x hx => chain_universe_ordinals hM hx
private def PureDefinable (M : MembershipStructure.{u}) {α : Type} (p : (α → M.α) → Prop) : Prop :=
  @Set.Definable M.α ∅ setMembershipLanguage M.str α {v | p v}

private def PureTerm (M : MembershipStructure.{u}) {α : Type} (f : (α → M.α) → M.α) : Prop :=
  @Set.DefinableFun M.α setMembershipLanguage M.str α ∅ f

private theorem pure_formula_iff (M : MembershipStructure.{u}) {α : Type} (p : (α → M.α) → Prop) :
    PureDefinable M p ↔ ∃ φ : MembershipFormula α, ∀ v, p v ↔ M.Realize φ v := by
  let := M.str
  change (∅ : Set M.α).Definable setMembershipLanguage {v | p v} ↔ _
  rw [Set.empty_definable_iff]
  apply exists_congr
  intro φ
  exact Set.ext_iff

private theorem pure_eq (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    PureDefinable M (fun v => v i = v j) := by
  let := M.str
  exact ⟨(Term.var i).equal (Term.var j), rfl⟩

private theorem pure_mem (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    PureDefinable M (fun v => M.mem (v i) (v j)) := by
  apply (pure_formula_iff M _).mpr
  refine ⟨membershipSymbol.formula₂ (.var i) (.var j), fun w => ?_⟩
  let := M.str
  change @Structure.RelMap _ M M.str _ membershipSymbol ![w i, w j] ↔
    (membershipSymbol.formula₂ (.var i) (.var j)).Realize w
  simp only [Formula.realize_rel₂, Term.realize_var]

private theorem pure_and (M : MembershipStructure.{u}) {α : Type} {p q : (α → M.α) → Prop}
    (hp : PureDefinable M p) (hq : PureDefinable M q) : PureDefinable M (fun v => p v ∧ q v) := by
  let := M.str
  exact Set.Definable.inter hp hq

private theorem pure_or (M : MembershipStructure.{u}) {α : Type} {p q : (α → M.α) → Prop}
    (hp : PureDefinable M p) (hq : PureDefinable M q) : PureDefinable M (fun v => p v ∨ q v) := by
  let := M.str
  exact Set.Definable.union hp hq

private theorem pure_not (M : MembershipStructure.{u}) {α : Type} {p : (α → M.α) → Prop}
    (hp : PureDefinable M p) : PureDefinable M (fun v => ¬p v) := by
  let := M.str
  exact Set.Definable.compl hp

private theorem pure_imp (M : MembershipStructure.{u}) {α : Type} {p q : (α → M.α) → Prop}
    (hp : PureDefinable M p) (hq : PureDefinable M q) : PureDefinable M (fun v => p v → q v) := by
  classical
  simpa only [imp_iff_not_or] using pure_or M (pure_not M hp) hq

private theorem pure_iff (M : MembershipStructure.{u}) {α : Type} {p q : (α → M.α) → Prop}
    (hp : PureDefinable M p) (hq : PureDefinable M q) : PureDefinable M (fun v => p v ↔ q v) := by
  simpa only [iff_def] using pure_and M (pure_imp M hp hq) (pure_imp M hq hp)

private theorem pure_exists (M : MembershipStructure.{u}) {α : Type}
    {p : M.α → (α → M.α) → Prop}
    (hp : PureDefinable M (fun v : (α ⊕ Unit) → M.α => p (v (.inr ())) (v ∘ Sum.inl))) :
    PureDefinable M (fun v => ∃ x, p x v) := by
  let := M.str
  have h := Set.Definable.exists_of_finite hp
  have heq : {v | ∃ a : Unit → M.α, p (a ()) v} = {v | ∃ x, p x v} := by
    ext v
    exact ⟨fun ⟨a, ha⟩ => ⟨a (), ha⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
  change (∅ : Set M.α).Definable setMembershipLanguage _
  rw [← heq]
  exact h

private theorem pure_forall (M : MembershipStructure.{u}) {α : Type}
    {p : M.α → (α → M.α) → Prop}
    (hp : PureDefinable M (fun v : (α ⊕ Unit) → M.α => p (v (.inr ())) (v ∘ Sum.inl))) :
    PureDefinable M (fun v => ∀ x, p x v) := by
  let := M.str
  have h := Set.Definable.forall_of_finite hp
  have heq : {v | ∀ a : Unit → M.α, p (a ()) v} = {v | ∀ x, p x v} := by
    ext v
    exact ⟨fun h x => h (fun _ => x), fun h a => h (a ())⟩
  change (∅ : Set M.α).Definable setMembershipLanguage _
  rw [← heq]
  exact h

private theorem pure_var (M : MembershipStructure.{u}) {α : Type} (i : α) : PureTerm M (fun v => v i) := by
  let := M.str
  exact Set.DefinableFun.proj setMembershipLanguage

private theorem pure_term_eq (M : MembershipStructure.{u}) {α : Type} {f g : (α → M.α) → M.α}
    (hf : PureTerm M f) (hg : PureTerm M g) : PureDefinable M (fun v => f v = g v) := by
  let := M.str
  exact Set.DefinableFun.ofPred_eq hf hg

private theorem pure_preimage (M : MembershipStructure.{u}) {α β : Type} [Finite α]
    {p : (α → M.α) → Prop} {f : (β → M.α) → α → M.α}
    (hp : PureDefinable M p) (hf : ∀ i, PureTerm M (fun v => f v i)) :
    PureDefinable M (fun v => p (f v)) := by
  let := M.str
  exact Set.Definable.preimage_map hf hp

private theorem pure_comp (M : MembershipStructure.{u}) {α β : Type} [Finite α]
    {f : (α → M.α) → M.α} {g : (β → M.α) → α → M.α}
    (hf : PureTerm M f) (hg : ∀ i, PureTerm M (fun v => g v i)) :
    PureTerm M (fun v => f (g v)) := by
  let := M.str
  exact Set.DefinableFun.comp hg hf

private theorem pure_term_mem (M : MembershipStructure.{u}) {α : Type} {f g : (α → M.α) → M.α}
    (hf : PureTerm M f) (hg : PureTerm M g) : PureDefinable M (fun v => M.mem (f v) (g v)) := by
  apply pure_preimage M (f := fun v => ![f v, g v]) (pure_mem M (0 : Fin 2) 1)
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
  · exact hf
  · exact hg

private theorem pure_graph (M : MembershipStructure.{u}) {α : Type} {f : (α → M.α) → M.α}
    (hf : PureDefinable M (fun v : Option α → M.α => f (v ∘ some) = v none)) : PureTerm M f := hf

private theorem pure_ite (M : MembershipStructure.{u}) {α : Type} {p : (α → M.α) → Prop} [DecidablePred p]
    {f g : (α → M.α) → M.α} (hp : PureDefinable M p)
    (hf : PureTerm M f) (hg : PureTerm M g) : PureTerm M (fun v => if p v then f v else g v) := by
  let := M.str
  exact Set.DefinableFun.ite hp hf hg

private theorem pure_reindex (M : MembershipStructure.{u}) {α β : Type}
    {p : (α → M.α) → Prop} (hp : PureDefinable M p) (f : α → β) :
    PureDefinable M (fun v => p (v ∘ f)) := by
  let := M.str
  exact Set.Definable.preimage_comp f hp

private theorem pure_transitive (M : MembershipStructure.{u}) {α : Type} (i : α) :
    PureDefinable M (fun v => InternalTransitive M (v i)) := by
  apply pure_forall M
  apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl i))
  apply pure_forall M
  exact pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inr ())))
    (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl i)))

private theorem pure_chain (M : MembershipStructure.{u}) {α : Type} (i : α) :
    PureDefinable M (fun v => InternalChain M (v i)) := by
  apply pure_exists M
  apply pure_and M (pure_transitive M (Sum.inr ()))
  apply pure_and M (pure_mem M (Sum.inl i) (Sum.inr ()))
  apply pure_forall M
  apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inr ())))
  apply pure_forall M
  apply pure_forall M
  exact pure_imp M (pure_mem M (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inr ()))))
    (pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))
      (pure_eq M (Sum.inl (Sum.inr ())) (Sum.inr ())))

private theorem pure_closure (M : MembershipStructure.{u}) {α : Type} (i j : α) :
    PureDefinable M (fun v => InternalClosure M (v i) (v j)) := by
  apply pure_and M (pure_transitive M j)
  apply pure_and M (pure_mem M i j)
  apply pure_forall M
  apply pure_imp M (pure_transitive M (Sum.inr ()))
  apply pure_imp M (pure_mem M (Sum.inl i) (Sum.inr ()))
  apply pure_forall M
  exact pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl j)))
    (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inr ())))

private theorem pure_tc (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    PureTerm M (fun v : Unit → M.α => InternalTC M hM (v ())) := by
  apply pure_graph M
  have hd := pure_closure M (some ()) none
  have heq (v : Option Unit → M.α) : InternalTC M hM (v (some ())) = v none ↔
      InternalClosure M (v (some ())) (v none) := by
    constructor
    · intro he
      rw [← he]
      exact internal_tc_spec hM _
    · exact internal_closure_unique (model_zermelo_of_zf hM) (internal_tc_spec hM _)
  simpa only [heq, Function.comp_apply] using hd

private theorem pure_chain_universe (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    PureDefinable M (fun v : Fin 1 → M.α => v 0 ∈ ChainUniverse M hM) := by
  apply pure_exists M
  apply pure_and M
  · apply pure_and M (pure_transitive M (Sum.inr ()))
    apply pure_exists M
    apply pure_and M (pure_chain M (Sum.inr ()))
    apply pure_forall M
    apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))
    apply pure_imp M (pure_chain M (Sum.inr ()))
    apply pure_term_mem M (pure_var M (Sum.inr ()))
    exact pure_comp M (g := fun v _ => v (Sum.inl (Sum.inr ()))) (pure_tc M hM)
      (fun _ => pure_var M (Sum.inl (Sum.inr ())))
  · exact pure_mem M (Sum.inl 0) (Sum.inr ())

private theorem pure_empty (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) {α : Type} :
    PureTerm M (fun _ : α → M.α => InternalEmpty M hM) := by
  apply pure_graph M
  have hd : PureDefinable M (fun v : Option α → M.α => ∀ z, ¬M.mem z (v none)) := by
    apply pure_forall M
    exact pure_not M (pure_mem M (Sum.inr ()) (Sum.inl none))
  have heq (v : Option α → M.α) : InternalEmpty M hM = v none ↔ ∀ z, ¬M.mem z (v none) := by
    constructor
    · intro h z
      rw [← h]
      exact internal_empty_spec hM z
    · intro h
      exact zermelo_extensionality hM (fun z => iff_of_false (internal_empty_spec hM z) (h z))
  simpa only [heq] using hd

private theorem pure_pair (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    PureTerm M (fun v : Fin 2 → M.α => InternalPair M hM (v 0) (v 1)) := by
  apply pure_graph M
  have hd : PureDefinable M (fun v : Option (Fin 2) → M.α => ∀ z,
      M.mem z (v none) ↔ z = v (some 0) ∨ z = v (some 1)) := by
    apply pure_forall M
    exact pure_iff M (pure_mem M (Sum.inr ()) (Sum.inl none))
      (pure_or M (pure_eq M (Sum.inr ()) (Sum.inl (some 0)))
        (pure_eq M (Sum.inr ()) (Sum.inl (some 1))))
  have heq (v : Option (Fin 2) → M.α) : InternalPair M hM (v (some 0)) (v (some 1)) = v none ↔
      ∀ z, M.mem z (v none) ↔ z = v (some 0) ∨ z = v (some 1) := by
    constructor
    · intro h z
      rw [← h]
      exact internal_pair_spec hM _ _ z
    · intro h
      exact zermelo_extensionality hM (fun z => (internal_pair_spec hM _ _ z).trans (h z).symm)
  simpa only [heq, Function.comp_apply] using hd

private theorem pure_ordered_pair (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    PureTerm M (fun v : Fin 2 → M.α => InternalOrderedPair M hM (v 0) (v 1)) := by
  apply pure_comp M (g := fun v => ![InternalPair M hM (v 0) (v 0), InternalPair M hM (v 0) (v 1)])
    (pure_pair M hM)
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i
  · exact pure_comp M (g := fun v _ => v 0) (pure_pair M hM) (fun _ => pure_var M 0)
  · exact pure_pair M hM

private theorem pure_graph_value (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j k : α) : PureDefinable M (fun v => InternalGraphValue M hM (v i) (v j) (v k)) := by
  apply pure_term_mem M _ (pure_var M i)
  apply pure_comp M (g := fun v => ![v j, v k]) (pure_ordered_pair M hM)
  intro l
  refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun r => Fin.elim0 r) l) l
  · exact pure_var M j
  · exact pure_var M k

private theorem pure_function (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j : α) : PureDefinable M (fun v => InternalFunction M hM (v i) (v j)) := by
  apply pure_and M
  · apply pure_forall M
    apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl j))
    apply pure_exists M
    apply pure_and M (pure_graph_value M hM (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    apply pure_forall M
    exact pure_imp M (pure_graph_value M hM (Sum.inl (Sum.inl (Sum.inl i)))
      (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
      (pure_eq M (Sum.inr ()) (Sum.inl (Sum.inr ())))
  · apply pure_forall M
    apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl i))
    apply pure_exists M
    apply pure_exists M
    apply pure_and M (pure_mem M (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl j))))
    apply pure_term_eq M (pure_var M (Sum.inl (Sum.inl (Sum.inr ()))))
    apply pure_comp M (g := fun v => ![v (Sum.inl (Sum.inr ())), v (Sum.inr ())]) (pure_ordered_pair M hM)
    intro l
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun r => Fin.elim0 r) l) l
    · exact pure_var M (Sum.inl (Sum.inr ()))
    · exact pure_var M (Sum.inr ())

private theorem pure_image (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i j k : α) : PureDefinable M (fun v => InternalImage M hM (v i) (v j) (v k)) := by
  apply pure_forall M
  apply pure_iff M (pure_mem M (Sum.inr ()) (Sum.inl k))
  apply pure_exists M
  exact pure_and M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl j)))
    (pure_graph_value M hM (Sum.inl (Sum.inl i)) (Sum.inr ()) (Sum.inl (Sum.inr ())))

private theorem pure_successor (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    PureTerm M (fun v : Unit → M.α => InternalSuccessor M hM (v ())) := by
  apply pure_graph M
  have hd : PureDefinable M (fun v : Option Unit → M.α =>
      ∀ z, M.mem z (v none) ↔ M.mem z (v (some ())) ∨ z = v (some ())) := by
    apply pure_forall M
    exact pure_iff M (pure_mem M (Sum.inr ()) (Sum.inl none))
      (pure_or M (pure_mem M (Sum.inr ()) (Sum.inl (some ())))
        (pure_eq M (Sum.inr ()) (Sum.inl (some ()))))
  have heq (v : Option Unit → M.α) : InternalSuccessor M hM (v (some ())) = v none ↔
      ∀ z, M.mem z (v none) ↔ M.mem z (v (some ())) ∨ z = v (some ()) := by
    constructor
    · intro h z
      rw [← h]
      exact internal_successor_spec hM _ z
    · intro h
      exact zermelo_extensionality hM (fun z => (internal_successor_spec hM _ z).trans (h z).symm)
  simpa only [heq, Function.comp_apply] using hd

private theorem pure_inductive (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i : α) : PureDefinable M (fun v => InternalInductive M hM (v i)) := by
  apply pure_and M (pure_term_mem M (pure_empty M hM) (pure_var M i))
  apply pure_forall M
  apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl i))
  apply pure_term_mem M _ (pure_var M (Sum.inl i))
  exact pure_comp M (g := fun v _ => v (Sum.inr ())) (pure_successor M hM)
    (fun _ => pure_var M (Sum.inr ()))

private theorem pure_natural (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (i : α) : PureDefinable M (fun v => InternalNatural M hM (v i)) := by
  apply pure_forall M
  exact pure_imp M (pure_inductive M hM (Sum.inr ())) (pure_mem M (Sum.inl i) (Sum.inr ()))

private theorem pure_omega (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) {α : Type} :
    PureTerm M (fun _ : α → M.α => InternalOmega M hM) := by
  apply pure_graph M
  have hd : PureDefinable M (fun v : Option α → M.α =>
      ∀ x, M.mem x (v none) ↔ InternalNatural M hM x) := by
    apply pure_forall M
    exact pure_iff M (pure_mem M (Sum.inr ()) (Sum.inl none)) (pure_natural M hM (Sum.inr ()))
  have heq (v : Option α → M.α) : InternalOmega M hM = v none ↔
      ∀ x, M.mem x (v none) ↔ InternalNatural M hM x := by
    constructor
    · intro h x
      rw [← h]
      exact internal_omega_spec hM x
    · intro h
      exact zermelo_extensionality hM (fun x => (internal_omega_spec hM x).trans (h x).symm)
  simpa only [heq] using hd

private theorem pure_seed_graph (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (a i j : α) : PureDefinable M (fun v =>
      InternalRecursionGraph M hM (SeedStep M hM (v a)) (v i) (v j)) := by
  classical
  apply pure_and M (pure_transitive M j)
  apply pure_and M (pure_function M hM i j)
  apply pure_forall M
  apply pure_forall M
  apply pure_imp M (pure_mem M (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl j)))
  apply pure_imp M (pure_graph_value M hM (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  apply pure_exists M
  apply pure_and M (pure_image M hM (Sum.inl (Sum.inl (Sum.inl i)))
    (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))
  apply pure_term_eq M (pure_var M (Sum.inl (Sum.inr ())))
  exact pure_ite M (pure_term_eq M (pure_var M (Sum.inl (Sum.inl (Sum.inr ())))) (pure_empty M hM))
    (pure_var M (Sum.inl (Sum.inl (Sum.inl a)))) (pure_var M (Sum.inr ()))

private theorem pure_recursive_seed_value (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory)
    {α : Type} (a i j : α) : PureDefinable M (fun v =>
      InternalRecursiveValue M hM (SeedStep M hM (v a)) (v i) (v j)) := by
  apply pure_exists M
  apply pure_exists M
  apply pure_and M (pure_seed_graph M hM (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact pure_and M (pure_mem M (Sum.inl (Sum.inl i)) (Sum.inr ()))
    (pure_graph_value M hM (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)))

private theorem pure_omega_recursive_value (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    PureDefinable M (fun v : Fin 2 → M.α =>
      InternalRecursiveValue M hM (SeedStep M hM (InternalOmega M hM)) (v 0) (v 1)) := by
  apply pure_preimage M (f := fun v => ![InternalOmega M hM, v 0, v 1])
    (pure_recursive_seed_value M hM (0 : Fin 3) 1 2)
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i) i
  · exact pure_omega M hM
  · exact pure_var M 0
  · exact pure_var M 1

private theorem pure_omega_tower (M : MembershipStructure.{u}) (hM : M.Models zermeloTheory) :
    PureDefinable M (fun v : Fin 1 → M.α => InternalTower M hM (InternalOmega M hM) (v 0)) := by
  apply pure_exists M
  apply pure_and M (pure_mem M (Sum.inl 0) (Sum.inr ()))
  apply pure_forall M
  apply pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inr ())))
  apply pure_or M (pure_term_eq M (pure_var M (Sum.inr ())) (pure_omega M hM))
  apply pure_and M (pure_not M (pure_term_eq M (pure_var M (Sum.inr ())) (pure_empty M hM)))
  apply pure_forall M
  exact pure_imp M (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inr ())))
    (pure_mem M (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))

private def DomainSet (δ : MembershipFormula Unit) (M : MembershipStructure.{u}) : Set M.α :=
  {x | M.Realize δ (fun _ => x)}

private abbrev DomainModel (δ : MembershipFormula Unit) (M : MembershipStructure.{u}) : MembershipStructure.{u} :=
  M.restrict (DomainSet δ M)

private def NestedFormula (δ ε : MembershipFormula Unit) : MembershipFormula Unit :=
  δ ⊓ relativizeBounded δ ε

private def Bridge (R : MembershipFormula (Fin 2)) (M : MembershipStructure.{u}) (x y : M.α) : Prop :=
  M.Realize R ![x, y]

private theorem domain_relativize (M : MembershipStructure.{u}) (δ : MembershipFormula Unit)
    {α : Type} (φ : MembershipFormula α) (v : α → (DomainModel δ M).α) :
    M.Realize (relativizeBounded δ φ) (Subtype.val ∘ v) ↔ (DomainModel δ M).Realize φ v := by
  have h := relativize_realize M (DomainSet δ M) δ (fun _ => Iff.rfl) φ v Fin.elim0
  have he : (Subtype.val ∘ (Fin.elim0 : Fin 0 → DomainSet δ M)) = (Fin.elim0 : Fin 0 → M.α) :=
    funext (fun i => Fin.elim0 i)
  rw [he] at h
  exact h

private theorem nested_domain (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (x : M.α) : x ∈ DomainSet (NestedFormula δ ε) M ↔
      ∃ hx : x ∈ DomainSet δ M, (⟨x, hx⟩ : DomainSet δ M) ∈ DomainSet ε (DomainModel δ M) := by
  change M.Realize (δ ⊓ relativizeBounded δ ε) (fun _ => x) ↔ _
  let := M.str
  rw [show M.Realize (δ ⊓ relativizeBounded δ ε) (fun _ => x) ↔
      M.Realize δ (fun _ => x) ∧ M.Realize (relativizeBounded δ ε) (fun _ => x) from Formula.realize_inf]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨hx, (domain_relativize M δ ε (fun _ => ⟨x, hx⟩)).mp he⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, (domain_relativize M δ ε (fun _ => ⟨x, hx⟩)).mpr he⟩

private def IsGraphIso (M : MembershipStructure.{u}) (D : Set M.α) (R : M.α → M.α → Prop) : Prop :=
  (∀ x, ∃ y, R x y) ∧ (∀ y, y ∈ D → ∃ x, R x y) ∧
    (∀ x y z w, R x z → R y w → (x = y ↔ z = w) ∧ (M.mem x y ↔ M.mem z w)) ∧
    (∀ x y, R x y → y ∈ D)

private def graphIsoSentence (δ : MembershipFormula Unit) (R : MembershipFormula (Fin 2)) : MembershipSentence :=
  (instantiateFormula R (![0, 1] : Fin 2 → Fin 2)).ex.all ⊓
  ((instantiateFormula δ (fun _ => (0 : Fin 1))).imp
    (instantiateFormula R (![1, 0] : Fin 2 → Fin 2)).ex).all ⊓
  ((instantiateFormula R (![0, 2] : Fin 2 → Fin 4)).imp
    ((instantiateFormula R (![1, 3] : Fin 2 → Fin 4)).imp
      ((eqFormula (n := 4) 0 1).iff (eqFormula 2 3) ⊓
        (memFormula (n := 4) 0 1).iff (memFormula 2 3)))).alls ⊓
  ((instantiateFormula R (![0, 1] : Fin 2 → Fin 2)).imp
    (instantiateFormula δ (fun _ => (1 : Fin 2)))).alls

private theorem graphIsoSentence_semantics (M : MembershipStructure.{u}) (δ : MembershipFormula Unit)
    (R : MembershipFormula (Fin 2)) : M.Realize (graphIsoSentence δ R) Empty.elim ↔
      IsGraphIso M (DomainSet δ M) (Bridge R M) := by
  let := M.str
  have hform {n : ℕ} (p : MembershipBoundedFormula n) :
      BoundedFormula.Realize p.alls Empty.elim (Fin.elim0 : Fin 0 → M) ↔
        ∀ v : Fin n → M, p.Realize Empty.elim v := by
    rw [← (show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _)]
    change p.alls.Realize (Empty.elim : Empty → M) ↔ _
    exact BoundedFormula.realize_alls
  rw [realize_sentence_bounded, graphIsoSentence]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, hform,
    realize_instantiateFormula, BoundedFormula.realize_iff, realize_eqFormula, realize_memFormula]
  have hpair (x y : M.α) :
      Fin.snoc (Fin.snoc Fin.elim0 x) y ∘ (![0, 1] : Fin 2 → Fin 2) = ![x, y] := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp [Fin.snoc]
  have hswap (x y : M.α) :
      Fin.snoc (Fin.snoc Fin.elim0 x) y ∘ (![1, 0] : Fin 2 → Fin 2) = ![y, x] := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp [Fin.snoc]
  simp only [hpair, hswap]
  change _ ↔ (_ ∧ _ ∧ _ ∧ _)
  simp only [and_assoc]
  apply and_congr Iff.rfl
  apply and_congr
  · rfl
  · apply and_congr
    · constructor
      · intro h x y z w
        have h1 : ![x, y, z, w] ∘ (![0, 2] : Fin 2 → Fin 4) = ![x, z] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        have h2 : ![x, y, z, w] ∘ (![1, 3] : Fin 2 → Fin 4) = ![y, w] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        have hh := h ![x, y, z, w]
        rw [h1, h2] at hh
        exact hh
      · intro h v
        have h1 : v ∘ (![0, 2] : Fin 2 → Fin 4) = ![v 0, v 2] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        have h2 : v ∘ (![1, 3] : Fin 2 → Fin 4) = ![v 1, v 3] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        rw [h1, h2]
        exact h (v 0) (v 1) (v 2) (v 3)
    · constructor
      · intro h x y
        have he : ![x, y] ∘ (![0, 1] : Fin 2 → Fin 2) = ![x, y] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        have hh := h ![x, y]
        rw [he] at hh
        exact hh
      · intro h v
        have he : v ∘ (![0, 1] : Fin 2 → Fin 2) = ![v 0, v 1] := by
          funext i
          refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
        rw [he]
        exact h (v 0) (v 1)

private def compatibleSentence (δ : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)) : MembershipSentence :=
  ((instantiateFormula δ (fun _ => (0 : Fin 2))).imp
    ((instantiateFormula δ (fun _ => (1 : Fin 2))).imp
      ((instantiateFormula R (![0, 1] : Fin 2 → Fin 2)).iff
        (instantiateFormula (relativizeBounded δ S) (![0, 1] : Fin 2 → Fin 2))))).alls

private def BridgeCompatible (M : MembershipStructure.{u}) (δ : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) : Prop :=
  ∀ x y : DomainSet δ M, Bridge R M x.val y.val ↔ Bridge S (DomainModel δ M) x y

private theorem compatibleSentence_semantics (M : MembershipStructure.{u}) (δ : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) : M.Realize (compatibleSentence δ R S) Empty.elim ↔
      BridgeCompatible M δ R S := by
  rw [compatibleSentence, MembershipStructure.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_instantiateFormula]
  have hv (v : Fin 2 → M.α) : v ∘ (![0, 1] : Fin 2 → Fin 2) = v := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
  simp only [hv]
  constructor
  · intro h x y
    have hh := h ![x.val, y.val] x.property y.property
    have hrel := domain_relativize M δ S ![x, y]
    have he : Subtype.val ∘ ![x, y] = ![x.val, y.val] := by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
    rw [he] at hrel
    exact hh.trans hrel
  · intro h v hx hy
    have hh := h ⟨v 0, hx⟩ ⟨v 1, hy⟩
    have he := domain_relativize M δ S ![⟨v 0, hx⟩, ⟨v 1, hy⟩]
    have hv' : ![v 0, v 1] = v := by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
    change M.Realize R ![v 0, v 1] ↔ _ at hh
    have hh' := hh.trans he.symm
    have he' : Subtype.val ∘ (![⟨v 0, hx⟩, ⟨v 1, hy⟩] : Fin 2 → DomainSet δ M) = v := by
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
    simpa only [hv', he'] using hh'

private def GoodInterpretation (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) : Prop :=
  IsGraphIso M (DomainSet (NestedFormula δ ε) M) (Bridge R M) ∧ BridgeCompatible M δ R S

private noncomputable def graphEquiv (M : MembershipStructure.{u}) {D : Set M.α}
    {R : M.α → M.α → Prop} (h : IsGraphIso M D R) : M.α ≃ D where
  toFun x := ⟨(h.1 x).choose, h.2.2.2 x _ (h.1 x).choose_spec⟩
  invFun y := (h.2.1 y.val y.property).choose
  left_inv x := by
    have hy := h.2.2.2 x _ (h.1 x).choose_spec
    exact ((h.2.2.1 (h.2.1 _ hy).choose x _ _ (h.2.1 _ hy).choose_spec
      (h.1 x).choose_spec).1).mpr rfl
  right_inv y := by
    apply Subtype.ext
    exact ((h.2.2.1 (h.2.1 y.val y.property).choose (h.2.1 y.val y.property).choose
      _ _ (h.1 _).choose_spec (h.2.1 y.val y.property).choose_spec).1).mp rfl

private theorem graphEquiv_graph (M : MembershipStructure.{u}) {D : Set M.α}
    {R : M.α → M.α → Prop} (h : IsGraphIso M D R) (x y : M.α) :
    R x y ↔ (graphEquiv M h x).val = y := by
  constructor
  · intro hxy
    exact ((h.2.2.1 x x _ y (h.1 x).choose_spec hxy).1).mp rfl
  · intro he
    exact he ▸ (h.1 x).choose_spec

private theorem graphEquiv_mem (M : MembershipStructure.{u}) {D : Set M.α}
    {R : M.α → M.α → Prop} (h : IsGraphIso M D R) (x y : M.α) :
    M.mem (graphEquiv M h x).val (graphEquiv M h y).val ↔ M.mem x y :=
  ((h.2.2.1 _ _ _ _ (h.1 x).choose_spec (h.1 y).choose_spec).2).symm
private def membershipEquiv (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (f : M.α ≃ N.α) (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y) :
    @FirstOrder.Language.Equiv setMembershipLanguage M.α N.α
      M.str N.str := by
  let := M.str
  let := N.str
  exact { toEquiv := f
          map_fun' := fun r => Empty.elim r
          map_rel' := fun r xs => by
            rcases r with ⟨hr⟩
            subst hr
            exact (relMap_membershipSymbol N (f ∘ xs)).trans
              ((hf (xs 0) (xs 1)).trans (relMap_membershipSymbol M xs).symm) }

private theorem iso_formula (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (f : M.α ≃ N.α) (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    {α : Type} (φ : MembershipFormula α) (v : α → M.α) :
    N.Realize φ (f ∘ v) ↔ M.Realize φ v := by
  let := M.str
  let := N.str
  exact StrongHomClass.realize_formula (membershipEquiv M N f hf) φ (v := v)

private theorem iso_models (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (f : M.α ≃ N.α) (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    (T : MembershipTheory) : N.Models T ↔ M.Models T := by
  constructor
  · rintro ⟨hn, hN⟩
    refine ⟨hn.map f.symm, fun σ hσ => ?_⟩
    have hv : (f ∘ (Empty.elim : Empty → M.α)) = (Empty.elim : Empty → N.α) :=
      funext (fun i => Empty.elim i)
    have h := iso_formula M N f hf σ Empty.elim
    rw [hv] at h
    exact h.mp (hN σ hσ)
  · rintro ⟨hm, hM⟩
    refine ⟨hm.map f, fun σ hσ => ?_⟩
    have hv : (f ∘ (Empty.elim : Empty → M.α)) = (Empty.elim : Empty → N.α) :=
      funext (fun i => Empty.elim i)
    have h := iso_formula M N f hf σ Empty.elim
    rw [hv] at h
    exact h.mpr (hM σ hσ)

private theorem iso_bridge (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (f : M.α ≃ N.α) (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    (R : MembershipFormula (Fin 2)) (x y : M.α) : Bridge R N (f x) (f y) ↔ Bridge R M x y := by
  have h := iso_formula M N f hf R ![x, y]
  have he : f ∘ ![x, y] = ![f x, f y] := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> rfl
  rw [he] at h
  exact h

private theorem iso_graphIso (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (f : M.α ≃ N.α) (hf : ∀ x y, N.mem (f x) (f y) ↔ M.mem x y)
    (δ : MembershipFormula Unit) (R : MembershipFormula (Fin 2))
    (h : IsGraphIso M (DomainSet δ M) (Bridge R M)) :
    IsGraphIso N (DomainSet δ N) (Bridge R N) := by
  have hσ := (graphIsoSentence_semantics M δ R).mpr h
  have hm := iso_formula M N f hf (graphIsoSentence δ R) Empty.elim
  have he : f ∘ (Empty.elim : Empty → M.α) = Empty.elim := funext (fun i => Empty.elim i)
  rw [he] at hm
  exact (graphIsoSentence_semantics N δ R).mp (hm.mpr hσ)

private def nestedEquiv (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit) :
    (DomainModel (NestedFormula δ ε) M).α ≃ (DomainModel ε (DomainModel δ M)).α where
  toFun x := ⟨⟨x.val, ((nested_domain M δ ε x.val).mp x.property).choose⟩,
    ((nested_domain M δ ε x.val).mp x.property).choose_spec⟩
  invFun x := ⟨x.val.val, (nested_domain M δ ε x.val.val).mpr ⟨x.val.property, x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def goodEquiv (M : MembershipStructure.{u}) {δ ε : MembershipFormula Unit}
    {R S : MembershipFormula (Fin 2)} (h : GoodInterpretation M δ ε R S) :
    M.α ≃ (DomainModel ε (DomainModel δ M)).α :=
  (graphEquiv M h.1).trans (nestedEquiv M δ ε)

private theorem goodEquiv_mem (M : MembershipStructure.{u}) {δ ε : MembershipFormula Unit}
    {R S : MembershipFormula (Fin 2)} (h : GoodInterpretation M δ ε R S) (x y : M.α) :
    (DomainModel ε (DomainModel δ M)).mem (goodEquiv M h x) (goodEquiv M h y) ↔ M.mem x y :=
  graphEquiv_mem M h.1 x y

private theorem goodEquiv_graph (M : MembershipStructure.{u}) {δ ε : MembershipFormula Unit}
    {R S : MembershipFormula (Fin 2)} (h : GoodInterpretation M δ ε R S) (x y : M.α) :
    Bridge R M x y ↔ (goodEquiv M h x).val.val = y :=
  graphEquiv_graph M h.1 x y
private theorem good_child (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2))
    (hM : GoodInterpretation M δ ε R S)
    (hNiso : IsGraphIso (DomainModel δ M)
      (DomainSet (NestedFormula ε δ) (DomainModel δ M)) (Bridge S (DomainModel δ M))) :
    GoodInterpretation (DomainModel δ M) ε δ S R := by
  let N := DomainModel δ M
  let P := DomainModel ε N
  let f := goodEquiv M hM
  have hf := goodEquiv_mem M hM
  refine ⟨hNiso, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  have hleft : Bridge S N (f a).val (f b).val ↔ Bridge R M a b := by
    rw [← hM.2 (f a).val (f b).val]
    have hga : Bridge R M a (f a).val.val := (goodEquiv_graph M hM _ _).mpr rfl
    have hgb : Bridge R M b (f b).val.val := (goodEquiv_graph M hM _ _).mpr rfl
    constructor
    · intro h
      have hgc : Bridge R M (f a).val.val (f ((f a).val.val)).val.val :=
        (goodEquiv_graph M hM _ _).mpr rfl
      have he1 : (f ((f a).val.val)).val.val = (f b).val.val :=
        ((hM.1.2.2.1 _ _ _ _ hgc h).1).mp rfl
      have he2 : (f a).val.val = b := ((hM.1.2.2.1 _ _ _ _ hgc hgb).1).mpr he1
      exact (goodEquiv_graph M hM a b).mpr he2
    · intro h
      have hb : (f a).val.val = b := (goodEquiv_graph M hM a b).mp h
      rw [hb]
      exact hgb
  exact hleft.trans (iso_bridge M P f hf R a b).symm

private theorem good_next_iso (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2))
    (hM : GoodInterpretation M δ ε R S)
    (_hN : GoodInterpretation (DomainModel δ M) ε δ S R) :
    IsGraphIso (DomainModel ε (DomainModel δ M))
      (DomainSet (NestedFormula δ ε) (DomainModel ε (DomainModel δ M)))
      (Bridge R (DomainModel ε (DomainModel δ M))) :=
  iso_graphIso M _ (goodEquiv M hM) (goodEquiv_mem M hM) _ _ hM.1

private theorem good_child_pair (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2))
    (hM : GoodInterpretation M δ ε R S)
    (hNiso : IsGraphIso (DomainModel δ M)
      (DomainSet (NestedFormula ε δ) (DomainModel δ M)) (Bridge S (DomainModel δ M))) :
    GoodInterpretation (DomainModel δ M) ε δ S R ∧
    IsGraphIso (DomainModel ε (DomainModel δ M))
      (DomainSet (NestedFormula δ ε) (DomainModel ε (DomainModel δ M)))
      (Bridge R (DomainModel ε (DomainModel δ M))) := by
  have hN := good_child M δ ε R S hM hNiso
  exact ⟨hN, good_next_iso M δ ε R S hM hN⟩

private def theoryFromPair (T U : MembershipTheory) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) : MembershipTheory :=
  T ∪ {σ | ∃ τ ∈ U, σ = relativizeBounded δ τ} ∪
    {graphIsoSentence (NestedFormula δ ε) R, compatibleSentence δ R S,
      relativizeBounded δ (graphIsoSentence (NestedFormula ε δ) S)}

private theorem domain_models (M : MembershipStructure.{u}) (δ : MembershipFormula Unit) (T : MembershipTheory)
    (hne : Nonempty (DomainModel δ M).α) :
    (DomainModel δ M).Models T ↔ ∀ τ ∈ T, M.Realize (relativizeBounded δ τ) Empty.elim := by
  have he : Subtype.val ∘ (Empty.elim : Empty → (DomainModel δ M).α) =
      (Empty.elim : Empty → M.α) := funext (fun i => Empty.elim i)
  constructor
  · intro h τ hτ
    have hr := domain_relativize M δ τ Empty.elim
    rw [he] at hr
    exact hr.mpr (h.2 τ hτ)
  · intro h
    refine ⟨hne, fun τ hτ => ?_⟩
    have hr := domain_relativize M δ τ Empty.elim
    rw [he] at hr
    exact hr.mp (h τ hτ)

private theorem theoryFromPair_models (M : MembershipStructure.{u}) (T U : MembershipTheory)
    (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)) :
    M.Models (theoryFromPair T U δ ε R S) ↔
      M.Models T ∧ (DomainModel δ M).Models U ∧ GoodInterpretation M δ ε R S ∧
      IsGraphIso (DomainModel δ M)
        (DomainSet (NestedFormula ε δ) (DomainModel δ M)) (Bridge S (DomainModel δ M)) := by
  constructor
  · intro h
    have hiso := (graphIsoSentence_semantics M (NestedFormula δ ε) R).mp
      (h.2 _ (Or.inr (by simp)))
    have hcomp := (compatibleSentence_semantics M δ R S).mp
      (h.2 _ (Or.inr (by simp)))
    have hdom : Nonempty (DomainModel δ M).α := by
      obtain ⟨x⟩ := h.1
      obtain ⟨y, hy⟩ := hiso.1 x
      obtain ⟨hyD, _⟩ := (nested_domain M δ ε y).mp (hiso.2.2.2 x y hy)
      exact ⟨⟨y, hyD⟩⟩
    refine ⟨⟨h.1, fun τ hτ => h.2 τ (Or.inl (.inl hτ))⟩,
      (domain_models M δ U hdom).mpr (fun τ hτ => h.2 _ (.inl (.inr ⟨τ, hτ, rfl⟩))),
      ⟨hiso, hcomp⟩, ?_⟩
    have hs := h.2 (relativizeBounded δ (graphIsoSentence (NestedFormula ε δ) S))
      (.inr (by simp))
    have hr := domain_relativize M δ (graphIsoSentence (NestedFormula ε δ) S) Empty.elim
    have he : Subtype.val ∘ (Empty.elim : Empty → (DomainModel δ M).α) =
      (Empty.elim : Empty → M.α) := funext (fun i => Empty.elim i)
    rw [he] at hr
    exact (graphIsoSentence_semantics _ _ _).mp (hr.mp hs)
  · rintro ⟨hT, hU, hgood, hiso⟩
    refine ⟨hT.1, fun τ hτ => ?_⟩
    rcases hτ with (hτ | ⟨σ, hσ, rfl⟩) | hτ
    · exact hT.2 τ hτ
    · exact (domain_models M δ U hU.1).mp hU σ hσ
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hτ
      rcases hτ with rfl | rfl | rfl
      · exact (graphIsoSentence_semantics M _ _).mpr hgood.1
      · exact (compatibleSentence_semantics M _ _ _).mpr hgood.2
      · have hr := domain_relativize M δ (graphIsoSentence (NestedFormula ε δ) S) Empty.elim
        have he : Subtype.val ∘ (Empty.elim : Empty → (DomainModel δ M).α) =
          (Empty.elim : Empty → M.α) := funext (fun i => Empty.elim i)
        rw [he] at hr
        exact hr.mpr ((graphIsoSentence_semantics _ _ _).mpr hiso)

private theorem theoryFromPair_child (M : MembershipStructure.{u}) (T U : MembershipTheory)
    (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2))
    (h : M.Models (theoryFromPair T U δ ε R S)) :
    (DomainModel δ M).Models (theoryFromPair U T ε δ S R) := by
  obtain ⟨hT, hU, hg, hi⟩ := (theoryFromPair_models M T U δ ε R S).mp h
  obtain ⟨hgc, hic⟩ := good_child_pair M δ ε R S hg hi
  apply (theoryFromPair_models _ U T ε δ S R).mpr
  exact ⟨hU, (iso_models M _ (goodEquiv M hg) (goodEquiv_mem M hg) T).mpr hT, hgc, hic⟩
private abbrev domainScheme (δ : MembershipFormula Unit) : InterpretationScheme where
  arity := 1
  domain := δ.relabel (fun _ => 0)
  equality := δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
    (Term.var (0, 0)).equal (Term.var (1, 0))
  membership := δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
    membershipSymbol.formula₂ (.var (0, 0)) (.var (1, 0))

private def roundTripFormula (R : MembershipFormula (Fin 2)) :
    MembershipFormula (Unit ⊕ (Fin 1 × Fin 1)) :=
  R.relabel (fun i => if i = 0 then .inl () else .inr (0, 0))

private noncomputable abbrev domainCoding (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (δ : MembershipFormula Unit) (f : N.α ≃ (DomainModel δ M).α) : ModelCoding M N where
  arity := 1
  domain v := v 0 ∈ DomainSet δ M
  decode v := f.symm ⟨v.val 0, v.property⟩

private theorem domainCoding_surjective (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (δ : MembershipFormula Unit) (f : N.α ≃ (DomainModel δ M).α) :
    Function.Surjective (domainCoding M N δ f).decode := by
  intro x
  exact ⟨⟨fun _ => (f x).val, (f x).property⟩, f.symm_apply_apply x⟩

private theorem domainScheme_realizes (M : MembershipStructure.{u}) (N : MembershipStructure.{v})
    (δ : MembershipFormula Unit) (f : N.α ≃ (DomainModel δ M).α)
    (hf : ∀ x y, (DomainModel δ M).mem (f x) (f y) ↔ N.mem x y) :
    (domainScheme δ).Realizes (domainCoding M N δ f) := by
  let := M.str
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro v
    exact (Formula.realize_relabel).symm
  · intro v
    change _ ↔ M.Realize
      (δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
        (Term.var (0, 0)).equal (Term.var (1, 0))) v
    change _ ↔ Formula.Realize _ v
    simp only [Formula.realize_inf, Formula.realize_relabel, Formula.realize_equal, Term.realize_var]
    constructor
    · rintro ⟨hx, hy, he⟩
      exact ⟨⟨hx, hy⟩, congrArg Subtype.val (f.symm.injective he)⟩
    · rintro ⟨⟨hx, hy⟩, he⟩
      exact ⟨hx, hy, congrArg f.symm (Subtype.ext he)⟩
  · intro v
    change _ ↔ M.Realize
      (δ.relabel (fun _ => (0, 0)) ⊓ δ.relabel (fun _ => (1, 0)) ⊓
        membershipSymbol.formula₂ (.var (0, 0)) (.var (1, 0))) v
    change _ ↔ Formula.Realize _ v
    simp only [Formula.realize_inf, Formula.realize_relabel, Formula.realize_rel₂, Term.realize_var]
    change _ ↔ (M.Realize δ (fun _ => v (0, 0)) ∧ M.Realize δ (fun _ => v (1, 0))) ∧
      M.mem (v (0, 0)) (v (1, 0))
    constructor
    · rintro ⟨hx, hy, he⟩
      refine ⟨⟨hx, hy⟩, ?_⟩
      have hh := (hf (f.symm ⟨v (0, 0), hx⟩) (f.symm ⟨v (1, 0), hy⟩)).mpr he
      rw [f.apply_symm_apply, f.apply_symm_apply] at hh
      exact hh
    · rintro ⟨⟨hx, hy⟩, he⟩
      refine ⟨hx, hy, (hf _ _).mp ?_⟩
      rw [f.apply_symm_apply, f.apply_symm_apply]
      exact he

private theorem roundTrip_formula_realize (M : MembershipStructure.{u}) (R : MembershipFormula (Fin 2))
    (v : Unit ⊕ (Fin 1 × Fin 1) → M.α) :
    @Formula.Realize _ M M.str _ (roundTripFormula R) v ↔
      Bridge R M (v (.inl ())) (v (.inr (0, 0))) := by
  let := M.str
  change Formula.Realize (R.relabel _) v ↔ _
  rw [Formula.realize_relabel]
  have he : v ∘ (fun i : Fin 2 => if i = 0 then Sum.inl () else Sum.inr (0, 0)) =
      ![v (.inl ()), v (.inr (0, 0))] := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp
  rw [he]
  rfl

private theorem good_uniform_forward (M : MembershipStructure.{u}) (δ ε : MembershipFormula Unit)
    (R S : MembershipFormula (Fin 2)) (h : GoodInterpretation M δ ε R S)
    (_hc : IsGraphIso (DomainModel δ M) (DomainSet (NestedFormula ε δ) (DomainModel δ M))
      (Bridge S (DomainModel δ M))) :
    ∃ (I : ModelCoding M (DomainModel δ M)) (J : ModelCoding (DomainModel δ M) M),
      Function.Surjective I.decode ∧ Function.Surjective J.decode ∧
        (domainScheme δ).Realizes I ∧ (domainScheme ε).Realizes J ∧
        UniformRoundTrip (domainScheme δ) (domainScheme ε) (roundTripFormula R) I J ∧
        UniformRoundTrip (domainScheme ε) (domainScheme δ) (roundTripFormula S) J I := by
  let N := DomainModel δ M
  let f := goodEquiv M h
  let I := domainCoding M N δ (_root_.Equiv.refl _)
  let J := domainCoding N M ε f
  refine ⟨I, J, domainCoding_surjective M N δ _, domainCoding_surjective N M ε _,
    domainScheme_realizes M N δ _ (fun _ _ => Iff.rfl),
    domainScheme_realizes N M ε f (goodEquiv_mem M h), ?_, ?_⟩
  · refine ⟨rfl, rfl, fun v => ?_⟩
    simp only [Fin.cast_refl, id_eq]
    rw [roundTrip_formula_realize M, goodEquiv_graph M h]
    change I.RoundTrip J v ↔ (f (v (.inl ()))).val.val = v (.inr (0, 0))
    constructor
    · rintro ⟨hv, hv', he⟩
      have hf : f (v (.inl ())) =
          (⟨⟨v (.inr (0, 0)), hv 0⟩, hv'⟩ : (DomainModel ε N).α) := by
        change f.symm (⟨⟨v (.inr (0, 0)), hv 0⟩, hv'⟩ : (DomainModel ε N).α) = v (.inl ()) at he
        rw [← he, f.apply_symm_apply]
      exact congrArg (fun z => z.val.val) hf
    · intro he
      have hv : ∀ j : Fin 1, I.domain (fun i => v (.inr (j, i))) := by
        intro j
        have hj : j = 0 := Subsingleton.elim _ _
        change v (.inr (j, 0)) ∈ DomainSet δ M
        rw [hj, ← he]
        exact (f (v (.inl ()))).val.property
      have he1 : (⟨v (.inr (0, 0)), hv 0⟩ : N.α) = (f (v (.inl ()))).val := Subtype.ext he.symm
      have hv' : J.domain (fun j => I.decode ⟨fun i => v (.inr (j, i)), hv j⟩) := by
        change (⟨v (.inr (0, 0)), hv 0⟩ : N.α) ∈ DomainSet ε N
        rw [he1]
        exact (f (v (.inl ()))).property
      refine ⟨hv, hv', ?_⟩
      change f.symm (⟨⟨v (.inr (0, 0)), hv 0⟩, hv'⟩ : (DomainModel ε N).α) = v (.inl ())
      have he2 : (⟨⟨v (.inr (0, 0)), hv 0⟩, hv'⟩ : (DomainModel ε N).α) = f (v (.inl ())) :=
        Subtype.ext he1
      rw [he2, f.symm_apply_apply]
  · refine ⟨rfl, rfl, fun v => ?_⟩
    simp only [Fin.cast_refl, id_eq]
    rw [roundTrip_formula_realize N]
    change J.RoundTrip I v ↔ Bridge S N (v (.inl ())) (v (.inr (0, 0)))
    have hh : Bridge S N (v (.inl ())) (v (.inr (0, 0))) ↔
        (f (v (.inl ())).val).val = (v (.inr (0, 0))).val :=
      (h.2 (v (.inl ())) (v (.inr (0, 0)))).symm.trans (goodEquiv_graph M h _ _)
    rw [hh]
    constructor
    · rintro ⟨hv, hv', he⟩
      have he0 : f.symm ⟨v (.inr (0, 0)), hv 0⟩ = (v (.inl ())).val := congrArg Subtype.val he
      have hf : f (v (.inl ())).val = ⟨v (.inr (0, 0)), hv 0⟩ := by
        rw [← he0, f.apply_symm_apply]
      exact congrArg (fun z => z.val.val) hf
    · intro he
      have he0 : (f (v (.inl ())).val).val = v (.inr (0, 0)) := Subtype.ext he
      have hv : ∀ j : Fin 1, J.domain (fun i => v (.inr (j, i))) := by
        intro j
        have hj : j = 0 := Subsingleton.elim _ _
        change v (.inr (j, 0)) ∈ DomainSet ε N
        rw [hj, ← he0]
        exact (f (v (.inl ())).val).property
      have hef : (⟨v (.inr (0, 0)), hv 0⟩ : (DomainModel ε N).α) = f (v (.inl ())).val :=
        Subtype.ext he0.symm
      have hi : J.decode ⟨fun i => v (.inr (0, i)), hv 0⟩ = (v (.inl ())).val := by
        change f.symm _ = _
        rw [hef, f.symm_apply_apply]
      have hv' : I.domain (fun j => J.decode ⟨fun i => v (.inr (j, i)), hv j⟩) := by
        change J.decode ⟨fun i => v (.inr (0, i)), hv 0⟩ ∈ DomainSet δ M
        rw [hi]
        exact (v (.inl ())).property
      exact ⟨hv, hv', Subtype.ext hi⟩
private theorem theoryFromPair_biInterpretable (T U : MembershipTheory)
    (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)) :
    BiInterpretableTheories.{u} (theoryFromPair T U δ ε R S) (theoryFromPair U T ε δ S R) := by
  refine ⟨domainScheme δ, domainScheme ε, roundTripFormula R, roundTripFormula S, ?_, ?_⟩
  · intro M hM
    have hM := (models_iff M _).mpr hM
    have hN := theoryFromPair_child M T U δ ε R S hM
    obtain ⟨_, _, hg, hc⟩ := (theoryFromPair_models M T U δ ε R S).mp hM
    obtain ⟨I, J, hI, hJ, hSi, hTj, hR, hS⟩ := good_uniform_forward M δ ε R S hg hc
    exact ⟨DomainModel δ M, I, J, (models_iff _ _).mp hN, hI, hJ, hSi, hTj, hR, hS⟩
  · intro N hN
    have hN := (models_iff N _).mpr hN
    have hM := theoryFromPair_child N U T ε δ S R hN
    obtain ⟨_, _, hg, hc⟩ := (theoryFromPair_models N U T ε δ S R).mp hN
    obtain ⟨J, I, hJ, hI, hTj, hSi, hS, hR⟩ := good_uniform_forward N ε δ S R hg hc
    exact ⟨DomainModel ε N, I, J, (models_iff _ _).mp hM, hI, hJ, hSi, hTj, hR, hS⟩

private theorem pure_encode (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    PureDefinable M (fun v : Fin 2 → M.α =>
      InternalEncode M hM (InternalOmega M (model_zermelo_of_zf hM)) (v 0) = v 1) := by
  have h := pure_omega_recursive_value M (model_zermelo_of_zf hM)
  have heq : (fun v : Fin 2 → M.α => InternalRecursiveValue M (model_zermelo_of_zf hM)
      (SeedStep M (model_zermelo_of_zf hM) (InternalOmega M (model_zermelo_of_zf hM))) (v 0) (v 1)) =
      (fun v => InternalEncode M hM (InternalOmega M (model_zermelo_of_zf hM)) (v 0) = v 1) := by
    funext v
    apply propext
    constructor
    · exact internal_recursive_value_unique (model_zermelo_of_zf hM)
        (internal_recursor_spec hM _ _ _)
    · intro he
      rw [← he]
      exact internal_recursor_spec hM _ _ _
  rwa [heq] at h

private theorem submodel_successor_eq {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x : D) :
    (InternalSuccessor (M.restrict D) hN x).val = InternalSuccessor M hM x.val := by
  apply zermelo_extensionality hM
  intro z
  rw [internal_successor_spec]
  constructor
  · intro hz
    let z' : D := ⟨z, ht hz (InternalSuccessor (M.restrict D) hN x).property⟩
    rcases (internal_successor_spec hN x z').mp hz with hzx | he
    · exact .inl hzx
    · exact .inr (congrArg Subtype.val he)
  · rintro (hzx | he)
    · let z' : D := ⟨z, ht hzx x.property⟩
      exact (internal_successor_spec hN x z').mpr (.inl hzx)
    · subst z
      exact (internal_successor_spec hN x x).mpr (.inr rfl)

private theorem submodel_inductive_iff {M : MembershipStructure.{u}} (hM : M.Models zermeloTheory)
    {D : Set M.α} (hN : (M.restrict D).Models zermeloTheory)
    (ht : ∀ {x y}, M.mem x y → y ∈ D → x ∈ D) (x : D) :
    InternalInductive (M.restrict D) hN x ↔ InternalInductive M hM x.val := by
  have he := submodel_empty_eq hM hN ht
  constructor
  · rintro ⟨he', hs⟩
    refine ⟨?_, ?_⟩
    · change M.mem (InternalEmpty (M.restrict D) hN).val x.val at he'
      rwa [he] at he'
    · intro y hy
      let y' : D := ⟨y, ht hy x.property⟩
      have h := hs y' hy
      change M.mem (InternalSuccessor (M.restrict D) hN y').val x.val at h
      rwa [submodel_successor_eq hM hN ht] at h
  · rintro ⟨he', hs⟩
    refine ⟨?_, ?_⟩
    · change M.mem (InternalEmpty (M.restrict D) hN).val x.val
      rw [he]
      exact he'
    · intro y hy
      change M.mem (InternalSuccessor (M.restrict D) hN y).val x.val
      rw [submodel_successor_eq hM hN ht]
      exact hs y.val hy

private theorem chain_model_omega_eq (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    (InternalOmega (M.restrict (ChainUniverse M hM)) (chain_universe_zermelo M hM)).val =
      InternalOmega M (model_zermelo_of_zf hM) := by
  let N := M.restrict (ChainUniverse M hM)
  let hN := chain_universe_zermelo M hM
  let hz := model_zermelo_of_zf hM
  have ht := @chain_universe_transitive _ hM
  let w : ChainUniverse M hM := ⟨InternalOmega M hz, chain_universe_ordinals hM (internal_omega_ordinal hz)⟩
  have hwN : InternalInductive N hN w := (submodel_inductive_iff hz hN ht w).mpr (internal_omega_inductive hz)
  have hwM : InternalInductive M hz (InternalOmega N hN).val :=
    (submodel_inductive_iff hz hN ht (InternalOmega N hN)).mp (internal_omega_inductive hN)
  apply zermelo_extensionality hz
  intro x
  constructor
  · intro hx
    let x' : ChainUniverse M hM := ⟨x, ht hx (InternalOmega N hN).property⟩
    exact (internal_omega_spec hN x').mp hx w hwN
  · intro hx
    exact (internal_omega_spec hz x).mp hx (InternalOmega N hN).val hwM

private theorem pure_encode_in_chain (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    PureDefinable (M.restrict (ChainUniverse M hM)) (fun v : Fin 2 → ChainUniverse M hM =>
      InternalEncode M hM (InternalOmega M (model_zermelo_of_zf hM)) (v 0).val = (v 1).val) := by
  let N := M.restrict (ChainUniverse M hM)
  let hN := chain_universe_zermelo M hM
  let a : ChainUniverse M hM := InternalOmega N hN
  have he := chain_model_omega_eq M hM
  have ha : ¬InternalChain M a.val := by
    rw [he]
    exact omega_not_chain (model_zermelo_of_zf hM)
  have h := pure_omega_recursive_value N hN
  have heq : (fun v : Fin 2 → N.α => InternalRecursiveValue N hN (SeedStep N hN a) (v 0) (v 1)) =
      (fun v => InternalEncode M hM (InternalOmega M (model_zermelo_of_zf hM)) (v 0).val = (v 1).val) := by
    funext v
    apply propext
    have hh := chain_model_recursive_encode hM a ha (v 0) (v 1)
    rw [he] at hh
    exact hh
  change PureDefinable N _
  rw [← heq]
  exact h

private theorem graph_iso_of_map (M : MembershipStructure.{u}) (D : Set M.α)
    (f : M.α → M.α) (hf : Function.Injective f)
    (hm : ∀ x y, M.mem (f x) (f y) ↔ M.mem x y)
    (R : M.α → M.α → Prop) (hR : ∀ x y, R x y ↔ f x = y)
    (hD : ∀ y, y ∈ D ↔ ∃ x, f x = y) : IsGraphIso M D R := by
  refine ⟨fun x => ⟨f x, (hR x _).mpr rfl⟩, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, he⟩ := (hD y).mp hy
    exact ⟨x, (hR x y).mpr he⟩
  · intro x y z w hx hy
    have hx' := (hR x z).mp hx
    have hy' := (hR y w).mp hy
    subst z
    subst w
    exact ⟨hf.eq_iff.symm, (hm x y).symm⟩
  · intro x y hxy
    exact (hD y).mpr ⟨x, (hR x y).mp hxy⟩

private theorem concrete_good_pair (M : MembershipStructure.{u}) (D : Set M.α)
    (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2))
    (hδ : DomainSet δ M = D) (f : M.α → M.α)
    (hf : Function.Injective f) (hfD : ∀ x, f x ∈ D)
    (hfm : ∀ x y, M.mem (f x) (f y) ↔ M.mem x y)
    (hε : ∀ x : D, x ∈ DomainSet ε (M.restrict D) ↔ ∃ y, f y = x.val)
    (hR : ∀ x y, Bridge R M x y ↔ f x = y)
    (hS : ∀ x y : D, Bridge S (M.restrict D) x y ↔ f x.val = y.val) :
    GoodInterpretation M δ ε R S ∧
      IsGraphIso (DomainModel δ M) (DomainSet (NestedFormula ε δ) (DomainModel δ M))
        (Bridge S (DomainModel δ M)) := by
  have hδpoint (x : M.α) : M.Realize δ (fun _ => x) ↔ x ∈ D := by
    change x ∈ DomainSet δ M ↔ x ∈ D
    rw [hδ]
  have hfirst : ∀ y, y ∈ DomainSet (NestedFormula δ ε) M ↔ ∃ x, f x = y := by
    intro y
    rw [nested_domain]
    change (∃ hy : y ∈ DomainSet δ M,
      (⟨y, hy⟩ : DomainSet δ M) ∈ DomainSet ε (M.restrict (DomainSet δ M))) ↔ _
    rw [hδ]
    constructor
    · rintro ⟨hy, hye⟩
      exact (hε ⟨y, hy⟩).mp hye
    · rintro ⟨x, rfl⟩
      exact ⟨hfD x, (hε ⟨f x, hfD x⟩).mpr ⟨x, rfl⟩⟩
  have hgood : GoodInterpretation M δ ε R S := by
    refine ⟨graph_iso_of_map M _ f hf hfm (Bridge R M) hR hfirst, ?_⟩
    change ∀ x y : DomainSet δ M, Bridge R M x.val y.val ↔
      Bridge S (M.restrict (DomainSet δ M)) x y
    rw [hδ]
    exact fun x y => (hR x.val y.val).trans (hS x y).symm
  refine ⟨hgood, ?_⟩
  change IsGraphIso (M.restrict (DomainSet δ M))
    (DomainSet (NestedFormula ε δ) (M.restrict (DomainSet δ M)))
    (Bridge S (M.restrict (DomainSet δ M)))
  rw [hδ]
  let N := M.restrict D
  let P := DomainModel ε N
  let e : M.α → P.α := fun x => ⟨⟨f x, hfD x⟩, (hε ⟨f x, hfD x⟩).mpr ⟨x, rfl⟩⟩
  have heinj : Function.Injective e := fun x y h => hf (congrArg (fun z => z.val.val) h)
  have hesurj : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := (hε y.val).mp y.property
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  let q := Equiv.ofBijective e ⟨heinj, hesurj⟩
  have hqmem : ∀ x y, P.mem (q x) (q y) ↔ M.mem x y := hfm
  have hqδ (x : M.α) : (q x) ∈ DomainSet δ P ↔ x ∈ D :=
    (iso_formula M P q hqmem δ (fun _ => x)).trans (hδpoint x)
  let g : N.α → N.α := fun x => ⟨f x.val, hfD x.val⟩
  have hginj : Function.Injective g := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgmem : ∀ x y, N.mem (g x) (g y) ↔ N.mem x y := fun x y => hfm x.val y.val
  apply graph_iso_of_map N _ g hginj hgmem (Bridge S N)
  · intro x y
    exact (hS x y).trans ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
  · intro y
    rw [nested_domain]
    constructor
    · rintro ⟨hyε, hyδ⟩
      let y' : P.α := ⟨y, hyε⟩
      obtain ⟨x, hx⟩ := q.surjective y'
      have hxD : x ∈ D := (hqδ x).mp (by rw [hx]; exact hyδ)
      refine ⟨⟨x, hxD⟩, Subtype.ext ?_⟩
      exact congrArg (fun z => z.val.val) hx
    · rintro ⟨x, rfl⟩
      have hxε : g x ∈ DomainSet ε N := (hε (g x)).mpr ⟨x.val, rfl⟩
      refine ⟨hxε, ?_⟩
      exact (hqδ x.val).mpr x.property

private theorem concrete_pair_formulas (M : MembershipStructure.{u}) (hM : M.Models zfTheory) :
    ∃ (δ ε : MembershipFormula Unit) (R S : MembershipFormula (Fin 2)),
      DomainSet δ M = ChainUniverse M hM ∧
      GoodInterpretation M δ ε R S ∧
      IsGraphIso (DomainModel δ M) (DomainSet (NestedFormula ε δ) (DomainModel δ M))
        (Bridge S (DomainModel δ M)) := by
  let D := ChainUniverse M hM
  let N := M.restrict D
  let hN := chain_universe_zermelo M hM
  let hz := model_zermelo_of_zf hM
  let a : M.α := InternalOmega M hz
  let aN : D := InternalOmega N hN
  have haN : aN.val = a := chain_model_omega_eq M hM
  have ha : ¬InternalChain M aN.val := by rw [haN]; exact omega_not_chain hz
  have hδdef := pure_reindex M (pure_chain_universe M hM) (fun _ => ())
  obtain ⟨δ, hδ⟩ := (pure_formula_iff M _).mp hδdef
  have hδeq : DomainSet δ M = D := Set.ext (fun x => (hδ (fun _ => x)).symm)
  have hεdef := pure_reindex N (pure_omega_tower N hN) (fun _ => ())
  obtain ⟨ε, hε⟩ := (pure_formula_iff N _).mp hεdef
  obtain ⟨R, hR⟩ := (pure_formula_iff M _).mp (pure_encode M hM)
  obtain ⟨S, hS⟩ := (pure_formula_iff N _).mp (pure_encode_in_chain M hM)
  have hε' (x : D) : x ∈ DomainSet ε N ↔ ∃ y, InternalEncode M hM a y = x.val := by
    have h := (hε (fun _ => x)).symm.trans (chain_model_tower_iff hM aN ha x)
    rw [haN] at h
    exact h
  obtain ⟨hg, hi⟩ := concrete_good_pair M D δ ε R S hδeq (InternalEncode M hM a)
    (internal_encode_injective hM a) (omega_encode_mem_chain_universe hM)
    (internal_encode_membership hM a) hε'
    (fun x y => (hR ![x, y]).symm) (fun x y => (hS ![x, y]).symm)
  exact ⟨δ, ε, R, S, hδeq, hg, hi⟩
private theorem membership_card_le_aleph0 : setMembershipLanguage.card ≤ Cardinal.aleph0 := by
  have : Countable setMembershipLanguage.Symbols := by
    unfold FirstOrder.Language.Symbols setMembershipLanguage
    infer_instance
  exact Cardinal.mk_le_aleph0

private theorem wellFounded_zf_model : ∃ M : MembershipStructure.{u}, M.Models zfTheory ∧ WellFounded M.mem := by
  let V := zfSetMembershipStructure.{u}
  let := V.str
  have hV : V.Models zfTheory := universe_zf
  have : Infinite ZFSet.{u} :=
    Infinite.of_injective (fun n : ℕ => Ordinal.toZFSet (n : Ordinal.{u}))
      (fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h))
  obtain ⟨N, ⟨j⟩, hcard⟩ := FirstOrder.Language.exists_elementaryEmbedding_card_eq_of_le
    setMembershipLanguage ZFSet.{u} Cardinal.aleph0 le_rfl
    (by simpa using membership_card_le_aleph0)
    (by simp)
  let M : MembershipStructure.{u} := ⟨N, N.str⟩
  have hjmem (x y : N) : V.mem (j x) (j y) ↔ M.mem x y :=
    j.map_rel membershipSymbol ![x, y]
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · have hc : Cardinal.mk N = Cardinal.aleph0 := hcard
    have hinf : Infinite N := Cardinal.aleph0_le_mk_iff.mp hc.ge
    exact hinf.nonempty
  · intro σ hσ
    change @Formula.Realize setMembershipLanguage N N.str Empty σ Empty.elim
    have hs := j.map_formula σ Empty.elim
    have he : (j ∘ (Empty.elim : Empty → N)) = (Empty.elim : Empty → ZFSet.{u}) :=
      funext (fun i => Empty.elim i)
    rw [he] at hs
    exact hs.mp (hV.2 σ hσ)
  · apply (ZFSet.mem_wf.onFun (f := j)).mono
    exact fun _ _ h => (hjmem _ _).mpr h
private theorem distinct_strengthenings :
    ∃ T₁ T₂ : MembershipTheory, zermeloTheory ⊆ T₁ ∧ zermeloTheory ⊆ T₂ ∧
      LogicallyDistinct.{u} T₁ T₂ ∧ BiInterpretableTheories.{u} T₁ T₂ := by
  obtain ⟨M, hM, _⟩ := wellFounded_zf_model.{u}
  obtain ⟨δ, ε, R, S, hδ, hg, hi⟩ := concrete_pair_formulas M hM
  let T₁ := theoryFromPair zfTheory zermeloTheory δ ε R S
  let T₂ := theoryFromPair zermeloTheory zfTheory ε δ S R
  have hN : (DomainModel δ M).Models zermeloTheory := by
    change (M.restrict (DomainSet δ M)).Models zermeloTheory
    rw [hδ]
    exact chain_universe_zermelo M hM
  have hMT : M.Models T₁ := (theoryFromPair_models M _ _ _ _ _ _).mpr ⟨hM, hN, hg, hi⟩
  have hNT : (DomainModel δ M).Models T₂ := theoryFromPair_child M _ _ _ _ _ _ hMT
  refine ⟨T₁, T₂, ?_, ?_, ?_, theoryFromPair_biInterpretable _ _ _ _ _ _⟩
  · exact fun σ hσ => Or.inl (Or.inl (Or.inl hσ))
  · exact fun σ hσ => Or.inl (Or.inl hσ)
  · intro he
    have hNT₁ := (he (DomainModel δ M)).mpr ((models_iff _ _).mp hNT)
    have hNF := ((theoryFromPair_models _ _ _ _ _ _ _).mp ((models_iff _ _).mpr hNT₁)).1
    have hr : (DomainModel δ M).Models replacementTheory :=
      ⟨hNF.1, fun σ hσ => hNF.2 σ (Or.inr hσ)⟩
    change (M.restrict (DomainSet δ M)).Models replacementTheory at hr
    rw [hδ] at hr
    exact chain_model_not_replacement M hM hr

private theorem all_universes_wellFounded_pair :
    ∃ M N : MembershipStructure.{u}, M.Models zermeloTheory ∧ N.Models zermeloTheory ∧
      WellFounded M.mem ∧ WellFounded N.mem ∧ M.BiInterpretable N ∧ ¬M.Isomorphic N := by
  obtain ⟨M, hM, hwf⟩ := wellFounded_zf_model.{u}
  let N := M.restrict (ChainUniverse M hM)
  have hN := chain_universe_zermelo M hM
  refine ⟨M, N, model_zermelo_of_zf hM, hN, hwf, hwf.onFun (f := Subtype.val),
    chain_model_biInterpretable M hM, ?_⟩
  rintro ⟨f, hf⟩
  have hNF := (iso_models M N f hf zfTheory).mpr hM
  exact chain_model_not_replacement M hM ⟨hNF.1, fun σ hσ => hNF.2 σ (.inr hσ)⟩


@[expose] public section

/-- The interpretation of a definable subclass by the one-coordinate inclusion coding. -/
theorem inclusionCoding_isInterpretation (M : MembershipStructure.{u}) (D : Set M)
    (hD : Set.univ.Definable setMembershipLanguage {v : Fin 1 → M | v 0 ∈ D}) :
    (inclusionCoding M D).IsInterpretation :=
  inclusion_interpretation M D hD

/-- Mathlib's universe of sets satisfies the membership theory of Zermelo–Fraenkel set theory. -/
theorem zfSet_model_zfTheory :
    @Theory.Model setMembershipLanguage ZFSet.{u} zfSetMembershipStructure.str zfTheory :=
  ((models_iff zfSetMembershipStructure zfTheory).mp universe_zf).2

/-- Every model of ZF has a definable inner model of Zermelo set theory containing all its
internal ordinals. This inner model fails replacement, is bi-interpretable with its ambient
model, and the inclusion coding is an interpretation. The ambient membership relation can be
externally ill-founded. -/
theorem exists_biInterpretable_innerModel (M : MembershipStructure.{u})
    (hM : M ⊨ zfTheory) :
    ∃ D : Set M,
      Set.univ.Definable setMembershipLanguage {v : Fin 1 → M | v 0 ∈ D} ∧
      (inclusionCoding M D).IsInterpretation ∧ M.IsTransitiveClass D ∧
      (∀ x, M.IsInternalOrdinal x → x ∈ D) ∧
      @Theory.Model _ D (M.restrict D).str zermeloTheory ∧
      ¬@Theory.Model _ D (M.restrict D).str replacementTheory ∧
      M.BiInterpretable (M.restrict D) := by
  have hEmpty : M ⊨ emptySentence :=
    hM.realize_of_mem emptySentence (zermeloTheory_subset_zfTheory emptySentence_mem_zermeloTheory)
  obtain ⟨x, _⟩ := (realize_emptySentence M).mp hEmpty
  have h := (models_iff M zfTheory).mpr ⟨⟨x⟩, hM⟩
  obtain ⟨D, hD, hI, htrans, hord, hZ, hR, hbi⟩ := all_models_inner_biinterpretation M h
  refine ⟨D, hD, hI, htrans, hord, ((models_iff _ _).mp hZ).2, ?_, hbi⟩
  exact fun hRep => hR ((models_iff _ _).mpr ⟨hZ.1, hRep⟩)

/-- Two nonempty, externally well-founded models of Zermelo set theory can be
bi-interpretable while failing to be isomorphic. -/
theorem exists_wellFounded_biInterpretable_zermelo_models :
    ∃ (M N : MembershipStructure.{u}), Nonempty M ∧ Nonempty N ∧
      M ⊨ zermeloTheory ∧ N ⊨ zermeloTheory ∧
      WellFounded M.mem ∧ WellFounded N.mem ∧ M.BiInterpretable N ∧
      ¬Nonempty (M ≃[setMembershipLanguage] N) := by
  obtain ⟨M, N, hM, hN, hwM, hwN, hbi, hne⟩ := all_universes_wellFounded_pair.{u}
  refine ⟨M, N, hM.1, hN.1, ((models_iff _ _).mp hM).2, ((models_iff _ _).mp hN).2,
    hwM, hwN, hbi, ?_⟩
  rintro ⟨f⟩
  refine hne ⟨f.toEquiv, fun x y => ?_⟩
  have h := f.map_rel membershipSymbol ![x, y]
  change @Structure.RelMap _ N N.str _ membershipSymbol (f ∘ ![x, y]) ↔
    @Structure.RelMap _ M M.str _ membershipSymbol ![x, y] at h
  exact (relMap_membershipSymbol N _).symm.trans
    (h.trans (relMap_membershipSymbol M _))

/-- Zermelo set theory fails semantic tightness and the two-model consequence of solidity. -/
theorem zermelo_not_semanticallyTight :
    ¬SemanticallyTight.{u} zermeloTheory ∧ ¬SemanticallySolid.{u} zermeloTheory := by
  obtain ⟨M, N, hnM, hnN, hM, hN, _, _, hbi, hne⟩ :=
    exists_wellFounded_biInterpretable_zermelo_models.{u}
  refine ⟨fun ht => hne (ht M N ⟨hnM, hM⟩ ⟨hnN, hN⟩ hbi), ?_⟩
  intro hs
  obtain ⟨I, J, hI, hJ, hround, _⟩ := hbi
  exact hne (hs M N I J ⟨hnM, hM⟩ ⟨hnN, hN⟩ hI hJ hround)

/-- Zermelo set theory fails tightness. It has two extensions with different classes of
nonempty models, bi-interpreted by a fixed pair of schemes and fixed composite formulas. -/
theorem zermelo_not_tight :
    ¬Tight.{u} zermeloTheory ∧
      ∃ T₁ T₂ : MembershipTheory, zermeloTheory ⊆ T₁ ∧ zermeloTheory ⊆ T₂ ∧
        LogicallyDistinct.{u} T₁ T₂ ∧ BiInterpretableTheories.{u} T₁ T₂ := by
  obtain ⟨T₁, T₂, h₁, h₂, hd, hb⟩ := distinct_strengthenings.{u}
  exact ⟨fun ht => ht T₁ T₂ h₁ h₂ hb hd, T₁, T₂, h₁, h₂, hd, hb⟩

end

end FirstOrder.Language.SetMembership
