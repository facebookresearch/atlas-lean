/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Semantics

/-!
# The first-order language and axioms of Zermelo set theory

The pure membership language has one binary relation symbol. The theory of Zermelo set theory
uses full separation and membership induction, and Zermelo–Fraenkel set theory adds functional
replacement. These definitions were promoted from this repository's FormalizedPapers
formalization of Freire and Hamkins, *Bi-interpretation in weak set theories*, Theorem 23.
-/

@[expose] public section

namespace FirstOrder.Language

universe u

/-- The pure first-order language of set theory: equality and one binary membership relation. -/
def setMembershipLanguage : FirstOrder.Language :=
  ⟨fun _ => Empty, fun n => PLift (n = 2)⟩


namespace SetMembership

open FirstOrder

/-- The unique binary relation symbol in the membership language. -/
def membershipSymbol : setMembershipLanguage.Relations 2 := ⟨rfl⟩

/-- Interpret the membership symbol using the given binary relation. -/
@[instance_reducible] def membershipStructure {M : Type u} (E : M → M → Prop) :
    setMembershipLanguage.Structure M where
  funMap f := Empty.elim f
  RelMap r xs := E (xs (Fin.cast r.down.symm 0)) (xs (Fin.cast r.down.symm 1))

/-- A first-order formula in the pure membership language with free variables indexed by α. -/
abbrev MembershipFormula (α : Type*) := setMembershipLanguage.Formula α

/-- A membership formula with n bounded variables and no free variables. -/
abbrev MembershipBoundedFormula (n : ℕ) := setMembershipLanguage.BoundedFormula Empty n

/-- A closed sentence in the membership language. -/
abbrev MembershipSentence := setMembershipLanguage.Sentence

/-- A theory in the pure membership language. -/
abbrev MembershipTheory := setMembershipLanguage.Theory

/-- The atomic formula asserting that variable i belongs to variable j. -/
def memFormula {n : ℕ} (i j : Fin n) : MembershipBoundedFormula n :=
  membershipSymbol.boundedFormula₂ (.var (.inr i)) (.var (.inr j))

/-- The atomic formula asserting equality of variables i and j. -/
def eqFormula {n : ℕ} (i j : Fin n) : MembershipBoundedFormula n :=
  (.var (.inr i) : setMembershipLanguage.Term (Empty ⊕ Fin n)).bdEqual (.var (.inr j))

/-- Substitute bounded-variable indices for the free variables of a membership formula. -/
def instantiateFormula {α : Type*} {n : ℕ} (φ : MembershipFormula α)
    (f : α → Fin n) : MembershipBoundedFormula n :=
  BoundedFormula.relabel (Sum.inr ∘ f) φ

/-- The formula saying that the value of variable i has no members. -/
def emptyFormula {n : ℕ} (i : Fin n) : MembershipBoundedFormula n :=
  (memFormula (Fin.last n) i.castSucc).not.all

/-- The formula saying that variable j is the von Neumann successor of variable i. -/
def successorFormula {n : ℕ} (i j : Fin n) : MembershipBoundedFormula n :=
  ((memFormula (Fin.last n) j.castSucc).iff
    (memFormula (Fin.last n) i.castSucc ⊔ eqFormula (Fin.last n) i.castSucc)).all

/-- The extensionality axiom in the membership language. -/
def extensionalitySentence : MembershipSentence :=
  (((memFormula (n := 3) 2 0).iff (memFormula 2 1)).all.imp
    (eqFormula 0 1)).alls

/-- The axiom asserting an empty set. -/
def emptySentence : MembershipSentence :=
  (emptyFormula (n := 1) 0).ex

/-- The axiom asserting an unordered pair for any two sets. -/
def pairingSentence : MembershipSentence :=
  ((memFormula (n := 4) 3 2).iff (eqFormula 3 0 ⊔ eqFormula 3 1)).all.ex.alls

/-- The axiom asserting the union of any set. -/
def unionSentence : MembershipSentence :=
  ((memFormula (n := 3) 2 1).iff
    (memFormula (n := 4) 3 0 ⊓ memFormula 2 3).ex).all.ex.all

/-- The axiom asserting the power set of any set. -/
def powersetSentence : MembershipSentence :=
  ((memFormula (n := 3) 2 1).iff
    ((memFormula (n := 4) 3 2).imp (memFormula 3 0)).all).all.ex.all

/-- The axiom asserting a set containing an empty set and closed under successor. -/
def infinitySentence : MembershipSentence :=
  ((emptyFormula (n := 2) 1 ⊓ memFormula 1 0).ex ⊓
    ((memFormula (n := 2) 1 0).imp
      (successorFormula (n := 3) 1 2 ⊓ memFormula 2 0).ex).all).ex

/-- A separation instance with n parameters and one distinguished element variable. -/
def separationSentence (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    MembershipSentence :=
  ((memFormula (n := n + 3) (Fin.natAdd n 2) (Fin.natAdd n 1)).iff
    (memFormula (Fin.natAdd n 2) (Fin.natAdd n 0) ⊓
      instantiateFormula φ (Sum.elim (Fin.castAdd 3) (fun _ => Fin.natAdd n 2)))).all.ex.alls

/-- A membership-induction instance with n parameters, the foundation convention of §9. -/
def inductionSentence (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    MembershipSentence :=
  ((((memFormula (n := n + 2) (Fin.natAdd n 1) (Fin.natAdd n 0)).imp
    (instantiateFormula φ (Sum.elim (Fin.castAdd 2) (fun _ => Fin.natAdd n 1)))).all.imp
    (instantiateFormula φ (Sum.elim (Fin.castAdd 1) (fun _ => Fin.natAdd n 0)))).all.imp
    (instantiateFormula φ (Sum.elim (Fin.castAdd 1) (fun _ => Fin.natAdd n 0))).all).alls

/-- Functional replacement for a binary formula with n parameters: the exact image is a set. -/
def replacementSentence (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Fin 2)) :
    MembershipSentence :=
  ((((memFormula (n := n + 2) (Fin.natAdd n 1) (Fin.natAdd n 0)).imp
    (instantiateFormula φ (Sum.elim (Fin.castAdd 3)
      (fun i => if i = 0 then Fin.natAdd n 1 else Fin.natAdd n 2)) ⊓
      ((instantiateFormula φ (Sum.elim (Fin.castAdd 4)
        (fun i => if i = 0 then Fin.natAdd n 1 else Fin.natAdd n 3))).imp
        (eqFormula (Fin.natAdd n 3) (Fin.natAdd n 2))).all).ex).all).imp
    ((memFormula (n := n + 3) (Fin.natAdd n 2) (Fin.natAdd n 1)).iff
      (memFormula (n := n + 4) (Fin.natAdd n 3) (Fin.natAdd n 0) ⊓
        instantiateFormula φ (Sum.elim (Fin.castAdd 4)
          (fun i => if i = 0 then Fin.natAdd n 3 else Fin.natAdd n 2))).ex).all.ex).alls

/-- Zermelo set theory with the full separation and membership-induction schemes, as in §9. -/
def zermeloTheory : MembershipTheory :=
  {extensionalitySentence, emptySentence, pairingSentence, unionSentence,
    powersetSentence, infinitySentence} ∪
  {σ | ∃ n φ, σ = separationSentence n φ} ∪
  {σ | ∃ n φ, σ = inductionSentence n φ}

/-- Every finite-parameter instance of first-order functional replacement. -/
def replacementTheory : MembershipTheory :=
  {σ | ∃ n φ, σ = replacementSentence n φ}

/-- Zermelo-Fraenkel set theory, without an object-level axiom of choice. -/
def zfTheory : MembershipTheory := zermeloTheory ∪ replacementTheory


/-- The membership relation interpreted in a structure for the pure membership language. -/
def memRel (M : Type u) [setMembershipLanguage.Structure M] (x y : M) : Prop :=
  Structure.RelMap membershipSymbol ![x, y]

/-- Reading back the relation used to construct a membership structure. -/
@[simp]
theorem memRel_membershipStructure {M : Type u} (E : M → M → Prop) (x y : M) :
    @memRel M (membershipStructure E) x y ↔ E x y :=
  Iff.rfl

/-- The membership symbol is evaluated at the two coordinates of its argument. -/
theorem relMap_membershipSymbol (M : Type u) [setMembershipLanguage.Structure M]
    (xs : Fin 2 → M) : Structure.RelMap membershipSymbol xs ↔ memRel M (xs 0) (xs 1) := by
  have h : ![xs 0, xs 1] = xs := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl
  rw [memRel, h]

end SetMembership
end FirstOrder.Language
end

open FirstOrder

namespace FirstOrder.Language.SetMembership

universe u

private theorem realize_sentence_bounded (M : Type u) [setMembershipLanguage.Structure M]
    (φ : MembershipSentence) : M ⊨ φ ↔ BoundedFormula.Realize (M := M) φ Empty.elim Fin.elim0 := by
  change BoundedFormula.Realize (M := M) φ default default ↔ _
  rw [show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
    show (default : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]

private theorem realize_alls_sentence (M : Type u) [setMembershipLanguage.Structure M]
    {n : ℕ} (φ : MembershipBoundedFormula n) :
    M ⊨ φ.alls ↔ ∀ v : Fin n → M, φ.Realize Empty.elim v :=
  (realize_sentence_bounded M _).trans BoundedFormula.realize_alls

private theorem snoc_three_assignment {A : Type*} {n : ℕ} (a : Fin n → A) (x y z : A) :
    (Fin.snoc (Fin.snoc (Fin.snoc a x) y) z ∘
      Sum.elim (Fin.castAdd 3) (fun _ : Unit => Fin.natAdd n (2 : Fin 3))) =
      Sum.elim a (fun _ => z) := by
  funext i
  cases i with
  | inl i =>
    simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc _ _ _
  | inr i => simp [Fin.snoc]

private theorem four_assignment {A : Type*} {n : ℕ} (a : Fin n → A) (x y z w : A) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a x) y) z) w ∘
      Sum.elim (Fin.castAdd 4)
        (fun i : Fin 2 => if i = 0 then Fin.natAdd n (1 : Fin 4) else Fin.natAdd n (3 : Fin 4))) =
        Sum.elim a ![y, w] := by
  funext i
  cases i with
  | inl i =>
    simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc _ _ _
  | inr i =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp [Fin.snoc]

private theorem three_assignment {A : Type*} {n : ℕ} (a : Fin n → A) (x y z : A) :
    (Fin.snoc (Fin.snoc (Fin.snoc a x) y) z ∘
      Sum.elim (Fin.castAdd 3)
        (fun i : Fin 2 => if i = 0 then Fin.natAdd n (1 : Fin 3) else Fin.natAdd n (2 : Fin 3))) =
        Sum.elim a ![y, z] := by
  funext i
  cases i with
  | inl i =>
    simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc _ _ _
  | inr i =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp [Fin.snoc]

private theorem four_assignment_image {A : Type*} {n : ℕ} (a : Fin n → A) (x y z w : A) :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc a x) y) z) w ∘
      Sum.elim (Fin.castAdd 4)
        (fun i : Fin 2 => if i = 0 then Fin.natAdd n (3 : Fin 4) else Fin.natAdd n (2 : Fin 4))) =
        Sum.elim a ![w, z] := by
  funext i
  cases i with
  | inl i =>
    simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castAdd]
    exact Fin.snoc_castSucc _ _ _
  | inr i =>
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.elim0 j) i) i <;> simp [Fin.snoc]

@[expose] public section

/-- A pure membership structure is determined by its binary membership relation. -/
theorem membershipStructure_memRel (M : Type u) [S : setMembershipLanguage.Structure M] :
    membershipStructure (memRel M) = S := by
  apply FirstOrder.Language.Structure.ext
  · funext n f
    exact Empty.elim f
  · funext n r xs
    rcases r with ⟨hr⟩
    subst hr
    exact propext (relMap_membershipSymbol M xs).symm

/-- Realizing atomic membership reads the two indicated values from the assignment. -/
theorem realize_memFormula {M : Type u} [setMembershipLanguage.Structure M] {n : ℕ}
    (i j : Fin n) (v : Fin n → M) :
    (memFormula i j).Realize Empty.elim v ↔ memRel M (v i) (v j) := by
  change Structure.RelMap membershipSymbol _ ↔ _
  rw [relMap_membershipSymbol]
  rfl

/-- Realizing atomic equality compares the indicated values in the assignment. -/
theorem realize_eqFormula {M : Type u} [setMembershipLanguage.Structure M] {n : ℕ}
    (i j : Fin n) (v : Fin n → M) :
    (eqFormula i j).Realize Empty.elim v ↔ v i = v j :=
  Iff.rfl

/-- The emptiness formula excludes all members of the indicated object. -/
theorem realize_emptyFormula {M : Type u} [setMembershipLanguage.Structure M] {n : ℕ}
    (i : Fin n) (v : Fin n → M) :
    (emptyFormula i).Realize Empty.elim v ↔ ∀ x, ¬memRel M x (v i) := by
  simp [emptyFormula, realize_memFormula]

/-- The successor has exactly the members of the original object and the object itself. -/
theorem realize_successorFormula {M : Type u} [setMembershipLanguage.Structure M] {n : ℕ}
    (i j : Fin n) (v : Fin n → M) :
    (successorFormula i j).Realize Empty.elim v ↔
      ∀ x, memRel M x (v j) ↔ memRel M x (v i) ∨ x = v i := by
  simp [successorFormula, realize_memFormula, realize_eqFormula]

/-- Realization of a formula whose free variables have been given bounded-variable indices. -/
theorem realize_instantiateFormula {M : Type u} [setMembershipLanguage.Structure M]
    {α : Type*} {n : ℕ} (φ : MembershipFormula α) (f : α → Fin n) (v : Fin n → M) :
    (instantiateFormula φ f).Realize Empty.elim v ↔ φ.Realize (v ∘ f) := by
  rw [instantiateFormula, BoundedFormula.realize_relabel]
  simp only [Fin.castAdd_zero, Function.comp_def, Fin.cast_refl, Sum.elim_inr]
  change BoundedFormula.Realize φ (v ∘ f) (v ∘ Fin.natAdd n) ↔
    BoundedFormula.Realize φ (v ∘ f) Fin.elim0
  rw [show (v ∘ Fin.natAdd n : Fin 0 → M) = Fin.elim0 from Subsingleton.elim _ _]

/-- Extensionality says that membership determines a set. -/
theorem realize_extensionalitySentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ extensionalitySentence ↔
      ∀ x y, (∀ z, memRel M z x ↔ memRel M z y) → x = y := by
  rw [extensionalitySentence, realize_alls_sentence]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memFormula, realize_eqFormula]
  constructor
  · intro h x y
    simpa [Fin.snoc] using h ![x, y]
  · intro h v
    simpa [Fin.snoc] using h (v 0) (v 1)

/-- The empty-set axiom gives an object with no members. -/
theorem realize_emptySentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ emptySentence ↔ ∃ x, ∀ y, ¬memRel M y x := by
  rw [realize_sentence_bounded, emptySentence]
  simp [Fin.snoc, realize_emptyFormula]

/-- Pairing gives an object whose only members are the two specified objects. -/
theorem realize_pairingSentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ pairingSentence ↔ ∀ x y, ∃ p, ∀ z,
      memRel M z p ↔ z = x ∨ z = y := by
  rw [pairingSentence, realize_alls_sentence]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memFormula, BoundedFormula.realize_sup, realize_eqFormula]
  constructor
  · intro h x y
    simpa [Fin.snoc] using h ![x, y]
  · intro h v
    simpa [Fin.snoc] using h (v 0) (v 1)

/-- Union gives an object consisting of the members of members of the given object. -/
theorem realize_unionSentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ unionSentence ↔ ∀ x, ∃ y, ∀ z,
      memRel M z y ↔ ∃ a, memRel M a x ∧ memRel M z a := by
  rw [realize_sentence_bounded, unionSentence]
  simp [Fin.snoc, realize_memFormula]

/-- The power-set axiom collects all subsets of the given object. -/
theorem realize_powersetSentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ powersetSentence ↔ ∀ x, ∃ p, ∀ z,
      memRel M z p ↔ ∀ a, memRel M a z → memRel M a x := by
  rw [realize_sentence_bounded, powersetSentence]
  simp [Fin.snoc, realize_memFormula]

/-- Infinity gives an object containing an empty set and closed under successor. -/
theorem realize_infinitySentence (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ infinitySentence ↔ ∃ w,
      (∃ e, (∀ z, ¬memRel M z e) ∧ memRel M e w) ∧
      ∀ x, memRel M x w → ∃ y,
        (∀ z, memRel M z y ↔ memRel M z x ∨ z = x) ∧ memRel M y w := by
  rw [realize_sentence_bounded, infinitySentence]
  simp [Fin.snoc, realize_memFormula, realize_emptyFormula, realize_successorFormula]

/-- Separation forms the subset selected by the formula at any parameter assignment. -/
theorem realize_separationSentence (M : Type u) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Unit)) :
    M ⊨ (separationSentence n φ) ↔
      ∀ a : Fin n → M, ∀ x, ∃ y, ∀ z,
        memRel M z y ↔ memRel M z x ∧ φ.Realize (Sum.elim a (fun _ => z)) := by
  rw [separationSentence, realize_alls_sentence]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    realize_memFormula, BoundedFormula.realize_inf, realize_instantiateFormula]
  constructor
  · intro h a x
    obtain ⟨y, hy⟩ := h (Fin.snoc a x)
    refine ⟨y, fun z => ?_⟩
    specialize hy z
    simpa [snoc_three_assignment, Fin.snoc, show n < n + 1 + 1 by omega] using hy
  · intro h a
    obtain ⟨y, hy⟩ := h (fun i => a i.castSucc) (a (Fin.last n))
    refine ⟨y, fun z => ?_⟩
    specialize hy z
    have ha : a = Fin.snoc (fun i => a i.castSucc) (a (Fin.last n)) :=
      (Fin.snoc_init_self a).symm
    rw [ha]
    simpa [snoc_three_assignment, Fin.snoc, show n < n + 1 + 1 by omega] using hy

/-- Membership induction for the property defined by a formula with fixed parameters. -/
theorem realize_inductionSentence (M : Type u) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Unit)) :
    M ⊨ (inductionSentence n φ) ↔
      ∀ a : Fin n → M,
        (∀ x, (∀ y, memRel M y x → φ.Realize (Sum.elim a (fun _ => y))) →
          φ.Realize (Sum.elim a (fun _ => x))) →
        ∀ x, φ.Realize (Sum.elim a (fun _ => x)) := by
  rw [inductionSentence, realize_alls_sentence]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, realize_memFormula, realize_instantiateFormula]
  apply forall_congr'
  intro a
  have h1 (x : M) :
      (Fin.snoc a x ∘ Sum.elim (Fin.castAdd 1) (fun _ : Unit => Fin.natAdd n 0)) =
        Sum.elim a (fun _ => x) := by
    funext i
    cases i with
    | inl i => simp [Fin.snoc, i.isLt]
    | inr i => cases i; simp [Fin.snoc]
  have h2 (x y : M) :
      (Fin.snoc (Fin.snoc a x) y ∘
        Sum.elim (Fin.castAdd 2) (fun _ : Unit => Fin.natAdd n (1 : Fin 2))) =
        Sum.elim a (fun _ => y) := by
    funext i
    cases i with
    | inl i =>
      simp only [Function.comp_apply, Sum.elim_inl, Fin.snoc_castAdd]
      exact Fin.snoc_castSucc _ _ _
    | inr i => cases i; simp [Fin.snoc]
  simp only [h1, h2]
  simp [Fin.snoc]

/-- A formula that defines a function on the members of a set has an image set. -/
theorem realize_replacementSentence (M : Type u) [setMembershipLanguage.Structure M] (n : ℕ)
    (φ : MembershipFormula (Fin n ⊕ Fin 2)) :
    M ⊨ (replacementSentence n φ) ↔
      ∀ a : Fin n → M, ∀ x,
        (∀ y, memRel M y x → ∃ z, φ.Realize (Sum.elim a ![y, z]) ∧
          ∀ w, φ.Realize (Sum.elim a ![y, w]) → w = z) →
        ∃ b, ∀ z, memRel M z b ↔ ∃ y, memRel M y x ∧ φ.Realize (Sum.elim a ![y, z]) := by
  rw [replacementSentence, realize_alls_sentence]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    realize_memFormula, BoundedFormula.realize_inf, realize_eqFormula, BoundedFormula.realize_iff,
    realize_instantiateFormula]
  constructor
  · intro h a x
    have hx := h (Fin.snoc a x)
    simpa [three_assignment, four_assignment, four_assignment_image, Fin.snoc,
      Nat.le_add_right, Nat.add_assoc] using hx
  · intro h a
    have ha : a = Fin.snoc (fun i => a i.castSucc) (a (Fin.last n)) :=
      (Fin.snoc_init_self a).symm
    rw [ha]
    simpa [three_assignment, four_assignment, four_assignment_image, Fin.snoc,
      Nat.le_add_right, Nat.add_assoc] using
      h (fun i => a i.castSucc) (a (Fin.last n))

/-- The extensionality axiom belongs to Zermelo set theory. -/
theorem extensionalitySentence_mem_zermeloTheory : extensionalitySentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- The empty axiom belongs to Zermelo set theory. -/
theorem emptySentence_mem_zermeloTheory : emptySentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- The pairing axiom belongs to Zermelo set theory. -/
theorem pairingSentence_mem_zermeloTheory : pairingSentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- The union axiom belongs to Zermelo set theory. -/
theorem unionSentence_mem_zermeloTheory : unionSentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- The powerset axiom belongs to Zermelo set theory. -/
theorem powersetSentence_mem_zermeloTheory : powersetSentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- The infinity axiom belongs to Zermelo set theory. -/
theorem infinitySentence_mem_zermeloTheory : infinitySentence ∈ zermeloTheory := by
  simp [zermeloTheory]

/-- Every separation instance belongs to Zermelo set theory. -/
theorem separationSentence_mem_zermeloTheory (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    separationSentence n φ ∈ zermeloTheory :=
  Or.inl (Or.inr ⟨n, φ, rfl⟩)

/-- Every induction instance belongs to Zermelo set theory. -/
theorem inductionSentence_mem_zermeloTheory (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Unit)) :
    inductionSentence n φ ∈ zermeloTheory :=
  Or.inr ⟨n, φ, rfl⟩

/-- Every replacement instance belongs to replacement. -/
theorem replacementSentence_mem_replacementTheory (n : ℕ) (φ : MembershipFormula (Fin n ⊕ Fin 2)) :
    replacementSentence n φ ∈ replacementTheory :=
  ⟨n, φ, rfl⟩

/-- Every axiom of Zermelo set theory is an axiom of ZF. -/
theorem zermeloTheory_subset_zfTheory : zermeloTheory ⊆ zfTheory :=
  Set.subset_union_left

/-- Every instance of replacement is an axiom of ZF. -/
theorem replacementTheory_subset_zfTheory : replacementTheory ⊆ zfTheory :=
  Set.subset_union_right

/-- A structure models Zermelo set theory exactly when it realizes all six individual axioms and
every instance of separation and membership induction. -/
theorem model_zermeloTheory_iff (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ zermeloTheory ↔
      M ⊨ extensionalitySentence ∧ M ⊨ emptySentence ∧ M ⊨ pairingSentence ∧
      M ⊨ unionSentence ∧ M ⊨ powersetSentence ∧ M ⊨ infinitySentence ∧
      (∀ n φ, M ⊨ separationSentence n φ) ∧ (∀ n φ, M ⊨ inductionSentence n φ) := by
  constructor
  · intro h
    exact ⟨h.realize_of_mem _ extensionalitySentence_mem_zermeloTheory,
      h.realize_of_mem _ emptySentence_mem_zermeloTheory,
      h.realize_of_mem _ pairingSentence_mem_zermeloTheory,
      h.realize_of_mem _ unionSentence_mem_zermeloTheory,
      h.realize_of_mem _ powersetSentence_mem_zermeloTheory,
      h.realize_of_mem _ infinitySentence_mem_zermeloTheory,
      fun n φ => h.realize_of_mem _ (separationSentence_mem_zermeloTheory n φ),
      fun n φ => h.realize_of_mem _ (inductionSentence_mem_zermeloTheory n φ)⟩
  · rintro ⟨hext, hempty, hpair, hunion, hpower, hinf, hsep, hind⟩
    apply (Theory.model_iff _).mpr
    intro σ hσ
    rcases hσ with (hσ | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hext
      · exact hempty
      · exact hpair
      · exact hunion
      · exact hpower
      · exact hinf
    · exact hsep n φ
    · exact hind n φ

/-- A structure models replacement exactly when it realizes every functional replacement instance. -/
theorem model_replacementTheory_iff (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ replacementTheory ↔ ∀ n φ, M ⊨ replacementSentence n φ := by
  constructor
  · intro h n φ
    exact h.realize_of_mem _ (replacementSentence_mem_replacementTheory n φ)
  · intro h
    apply (Theory.model_iff _).mpr
    intro σ hσ
    rcases hσ with ⟨n, φ, rfl⟩
    exact h n φ

/-- A structure models ZF exactly when it models both Zermelo set theory and replacement. -/
theorem model_zfTheory_iff (M : Type u) [setMembershipLanguage.Structure M] :
    M ⊨ zfTheory ↔ M ⊨ zermeloTheory ∧ M ⊨ replacementTheory :=
  Theory.model_union_iff

end

end FirstOrder.Language.SetMembership
