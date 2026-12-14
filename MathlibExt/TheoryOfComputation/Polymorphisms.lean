/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

/-!
# Polymorphisms of a finite relational template

The polymorphisms of a finite relational template are the positive-arity operations on its domain
that preserve every relation. They are the homomorphisms from the categorical powers of the
template, contain the projections, are closed under superposition, and preserve every
primitive-positive definable relation; the unary ones are the endomorphisms.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-- An `n`-ary operation on the finite domain of `A`. -/
abbrev Operation (A : FinRelStruct) (n : ℕ) :=
  (Fin n → Fin A.2.1) → Fin A.2.1

/-- Coordinatewise preservation of an `m`-ary relation by an `n`-ary operation. -/
def Preserves (A : FinRelStruct) (n m : ℕ) (f : Operation A n)
    (S : Set (Fin m → Fin A.2.1)) : Prop :=
  ∀ t : Fin n → Fin m → Fin A.2.1,
    (∀ i, t i ∈ S) → (fun j => f (fun i => t i j)) ∈ S

/-- The interpretation of a basic relation of the template. -/
def basicRelation (A : FinRelStruct) (s : Fin A.1.length) :
    Set (Fin (A.1.getD s.val 0) → Fin A.2.1) :=
  { t | List.ofFn (fun j => (t j).val) ∈ A.2.2.getD s.val [] }

/-- A polymorphism is a positive-arity operation preserving every basic relation. -/
def IsPolymorphism (A : FinRelStruct) (n : ℕ) (f : Operation A n) : Prop :=
  0 < n ∧ ∀ s : Fin A.1.length,
    Preserves A n (A.1.getD s.val 0) f (basicRelation A s)

/-- The arity-indexed family `Pol(A)` of all positive-arity polymorphisms. -/
def Pol (A : FinRelStruct) (n : ℕ) : Set (Operation A n) :=
  { f | IsPolymorphism A n f }

/-- Identification of the domain of the categorical power with a finite interval. -/
noncomputable def powerEquiv (A : FinRelStruct) (n : ℕ) :
    (Fin n → Fin A.2.1) ≃ Fin (A.2.1 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

open Classical in
/-- The categorical power: a tuple belongs to a relation exactly when each coordinate
belongs to that relation of `A`. Domain elements are encoded using `powerEquiv`. -/
noncomputable def categoricalPower (A : FinRelStruct) (n : ℕ) : FinRelStruct :=
  (A.1, A.2.1 ^ n, List.ofFn fun s : Fin A.1.length =>
    ((Finset.univ.filter fun t : Fin (A.1.getD s.val 0) → Fin (A.2.1 ^ n) =>
      ∀ i : Fin n, (fun j => (powerEquiv A n).symm (t j) i) ∈ basicRelation A s).toList.map
        fun t => List.ofFn (fun j => (t j).val)))

/-- The map from the encoded power domain induced by an operation, extended by zero
outside the domain to match `IsHom`'s natural-number interface. -/
noncomputable def powerMap (A : FinRelStruct) (n : ℕ) (f : Operation A n) : ℕ → ℕ :=
  fun x => if h : x < A.2.1 ^ n then (f ((powerEquiv A n).symm ⟨x, h⟩)).val else 0

/-- The domain map of a unary operation, extended by zero outside the domain. -/
def unaryMap (A : FinRelStruct) (f : Operation A 1) : ℕ → ℕ :=
  fun x => if h : x < A.2.1 then (f (fun _ => ⟨x, h⟩)).val else 0

/-- An operation is idempotent when it fixes every constant tuple. -/
def IsIdempotent (A : FinRelStruct) (n : ℕ) (f : Operation A n) : Prop :=
  ∀ x : Fin A.2.1, f (fun _ => x) = x

/-- Parameter-free relation and equality atoms in `k` variables; argument maps allow
repeated variables. -/
inductive PPAtom (A : FinRelStruct) (k : ℕ) where
  | rel (s : Fin A.1.length) (args : Fin (A.1.getD s.val 0) → Fin k)
  | equal (i j : Fin k)

/-- Satisfaction of an atomic formula by an assignment in the template domain. -/
def PPAtom.Realize (A : FinRelStruct) (k : ℕ) (v : Fin k → Fin A.2.1) :
    PPAtom A k → Prop
  | .rel s args => (fun j => v (args j)) ∈ basicRelation A s
  | .equal i j => v i = v j

/-- A relation is primitive-positive definable when an existentially quantified finite
conjunction of relation and equality atoms defines it, without named parameters. -/
def PPDefinable (A : FinRelStruct) (m : ℕ) (S : Set (Fin m → Fin A.2.1)) : Prop :=
  ∃ (k : ℕ) (ψ : List (PPAtom A (m + k))),
    ∀ x : Fin m → Fin A.2.1, x ∈ S ↔
      ∃ y : Fin k → Fin A.2.1, ∀ a ∈ ψ, PPAtom.Realize A (m + k) (Fin.append x y) a

/-! ### Proofs -/

section Proofs

variable (A : FinRelStruct)

/-- Every projection is a polymorphism. -/
theorem proj_mem_Pol (n : ℕ) (hn : 0 < n) (i : Fin n) : (fun x => x i) ∈ Pol A n :=
  ⟨hn, fun _ _ ht => ht i⟩

/-- Polymorphisms are closed under superposition. -/
theorem comp_mem_Pol {n m : ℕ} (hm : 0 < m) (f : Operation A n) (g : Fin n → Operation A m)
    (hf : f ∈ Pol A n) (hg : ∀ i, g i ∈ Pol A m) : (fun x => f (fun i => g i x)) ∈ Pol A m :=
  ⟨hm, fun s t ht => hf.2 s (fun i j => g i (fun l => t l j)) (fun i => (hg i).2 s t ht)⟩

/-- Polymorphisms preserve every primitive-positive definable relation. -/
theorem preserves_of_ppDefinable {n m : ℕ} (f : Operation A n) (hf : f ∈ Pol A n)
    (S : Set (Fin m → Fin A.2.1)) (hS : PPDefinable A m S) : Preserves A n m f S := by
  obtain ⟨k, ψ, hψ⟩ := hS
  intro t ht
  choose y hy using fun i => (hψ (t i)).1 (ht i)
  refine (hψ _).2 ⟨fun l => f (fun i => y i l), fun a ha => ?_⟩
  have happ : ∀ b, Fin.append (fun j => f (fun i => t i j)) (fun l => f (fun i => y i l)) b =
      f (fun i => Fin.append (t i) (y i) b) := by
    intro b
    refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;> simp [Fin.append_left, Fin.append_right]
  cases a with
  | rel s args =>
    simp only [PPAtom.Realize, happ]
    exact hf.2 s (fun i j => Fin.append (t i) (y i) (args j)) (fun i => hy i _ ha)
  | equal a b =>
    simp only [PPAtom.Realize, happ]
    exact congrArg f (funext fun i => hy i _ ha)

/-- The relations of a well-formed template list tuples of domain elements of the right length. -/
private theorem exists_tuple_of_mem {A : FinRelStruct} (hA : TemplateWellFormed A) {s : ℕ}
    (hs : s < A.1.length) {t : List ℕ} (ht : t ∈ A.2.2.getD s []) :
    ∃ T : Fin (A.1.getD s 0) → Fin A.2.1, List.ofFn (fun j => (T j).val) = t := by
  obtain ⟨hlen, hlt⟩ := hA.2.2.2 s hs t ht
  refine ⟨fun j => ⟨t[j.val]'(by have := j.isLt; omega), hlt _ (List.getElem_mem _)⟩, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  simp

/-- Unary polymorphisms are exactly endomorphisms. -/
theorem mem_Pol_one_iff (hA : TemplateWellFormed A) (f : Operation A 1) :
    f ∈ Pol A 1 ↔ IsHom A A (unaryMap A f) := by
  constructor
  · rintro ⟨-, hf⟩
    refine ⟨fun x hx => ?_, rfl, fun s hs t ht => ?_⟩
    · simp only [unaryMap, hx, dite_true]
      exact (f _).isLt
    · obtain ⟨T, rfl⟩ := exists_tuple_of_mem hA hs ht
      have h := hf ⟨s, hs⟩ (fun _ => T) (fun _ => ht)
      change List.ofFn (fun j => (f fun _ => T j).val) ∈ A.2.2.getD s [] at h
      convert h using 1
      rw [List.map_ofFn]
      congr 1
      funext j
      simp [unaryMap]
  · rintro ⟨-, -, hhom⟩
    refine ⟨Nat.one_pos, fun s T hT => ?_⟩
    have h := hhom s.val s.isLt _ (hT 0)
    change List.ofFn (fun j => (f fun i => T i j).val) ∈ A.2.2.getD s.val []
    convert h using 1
    rw [List.map_ofFn]
    congr 1
    funext j
    have hT0 : (fun i : Fin 1 => T i j) = fun _ => T 0 j :=
      funext fun i => by rw [Subsingleton.elim i 0]
    simp [unaryMap, hT0]

/-- The tuples of a relation of the categorical power. -/
private theorem mem_categoricalPower {n : ℕ} {s : ℕ} (hs : s < A.1.length) {t : List ℕ} :
    t ∈ (categoricalPower A n).2.2.getD s [] ↔
      ∃ T : Fin (A.1.getD s 0) → Fin (A.2.1 ^ n),
        (∀ i : Fin n, (fun j => (powerEquiv A n).symm (T j) i) ∈ basicRelation A ⟨s, hs⟩) ∧
          List.ofFn (fun j => (T j).val) = t := by
  classical
  have hlen : s < (List.ofFn fun s : Fin A.1.length =>
      ((Finset.univ.filter fun t : Fin (A.1.getD s.val 0) → Fin (A.2.1 ^ n) =>
        ∀ i : Fin n, (fun j => (powerEquiv A n).symm (t j) i) ∈ basicRelation A s).toList.map
          fun t => List.ofFn (fun j => (t j).val))).length := by
    simpa using hs
  unfold categoricalPower
  simp only
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem map_powerMap {n : ℕ} (f : Operation A n) {m : ℕ}
    (T : Fin m → Fin (A.2.1 ^ n)) :
    (List.ofFn fun j => (T j).val).map (powerMap A n f) =
      List.ofFn fun j => (f ((powerEquiv A n).symm (T j))).val := by
  rw [List.map_ofFn]
  congr 1
  funext j
  simp [powerMap]

/-- Polymorphisms are exactly homomorphisms from the categorical powers. -/
theorem mem_Pol_iff_isHom (n : ℕ) (hn : 0 < n) (f : Operation A n) :
    f ∈ Pol A n ↔ IsHom (categoricalPower A n) A (powerMap A n f) := by
  constructor
  · rintro ⟨-, hf⟩
    refine ⟨fun x hx => ?_, rfl, fun s hs t ht => ?_⟩
    · simp only [powerMap, show x < A.2.1 ^ n from hx, dite_true]
      exact (f _).isLt
    · obtain ⟨T, hT, rfl⟩ := (mem_categoricalPower A hs).1 ht
      rw [map_powerMap]
      exact hf ⟨s, hs⟩ (fun i j => (powerEquiv A n).symm (T j) i) hT
  · rintro ⟨-, -, hhom⟩
    refine ⟨hn, fun s u hu => ?_⟩
    have hmem := (mem_categoricalPower A (n := n) s.isLt).2
      ⟨fun j => powerEquiv A n (fun i => u i j), fun i => by simpa using hu i, rfl⟩
    have h := hhom s.val s.isLt _ hmem
    rw [map_powerMap] at h
    simp only [Equiv.symm_apply_apply] at h
    exact h

end Proofs

/-- Polymorphisms of a finite nonempty relational template are precisely homomorphisms
from its categorical powers. They contain every projection, are closed under superposition
(hence form a clone), and preserve every primitive-positive definable relation. Unary
polymorphisms are exactly endomorphisms. Idempotence is the additional property
`IsIdempotent`, not a requirement on every polymorphism.

We use the standard positive-arity clone convention of Bulatov, Jeavons and Krokhin;
`TemplateWellFormed` supplies the finite signature, positive relation arities, and nonempty
finite domain. The domain size is arbitrary, not restricted to two elements.

Sources: Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the Complexity of
Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005); Dmitriy Zhuk,
"A Proof of the CSP Dichotomy Conjecture", FOCS (2017), Journal of the ACM (2020),
https://arxiv.org/abs/1704.01914. -/
public theorem polymorphisms_clone_wanted (A : FinRelStruct)
    (hA : TemplateWellFormed A) :
    (∀ (n : ℕ), 0 < n → ∀ f : Operation A n,
      f ∈ Pol A n ↔ IsHom (categoricalPower A n) A (powerMap A n f)) ∧
    (∀ (n : ℕ), 0 < n → ∀ i : Fin n, (fun x => x i) ∈ Pol A n) ∧
    (∀ (n m : ℕ), 0 < n → 0 < m → ∀ (f : Operation A n)
      (g : Fin n → Operation A m), f ∈ Pol A n → (∀ i, g i ∈ Pol A m) →
        (fun x => f (fun i => g i x)) ∈ Pol A m) ∧
    (∀ f : Operation A 1, f ∈ Pol A 1 ↔ IsHom A A (unaryMap A f)) ∧
    (∀ (n m : ℕ), 0 < n → ∀ (f : Operation A n) (S : Set (Fin m → Fin A.2.1)),
      f ∈ Pol A n → PPDefinable A m S → Preserves A n m f S) :=
  ⟨fun n hn f => mem_Pol_iff_isHom A n hn f, fun n hn i => proj_mem_Pol A n hn i,
    fun _ _ _ hm f g hf hg => comp_mem_Pol A hm f g hf hg, fun f => mem_Pol_one_iff A hA f,
    fun _ _ _ f S hf hS => preserves_of_ppDefinable A f hf S hS⟩

end MetaMathlibExt.Complexity.CSP
