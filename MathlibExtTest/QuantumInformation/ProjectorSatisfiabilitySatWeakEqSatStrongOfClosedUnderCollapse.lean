/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra
import MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

namespace MathlibExtTest.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

open MathlibExt.QuantumInformation.PartialBooleanAlgebra
open MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

universe u

/-- The two-element structure on `Bool` in which every pair is commeasurable. -/
private def boolStructure : PartialBooleanStructure Bool where
  zero := false
  one := true
  commeas _ _ := True
  neg := not
  join a b _ := a || b
  meet a b _ := a && b

/-- The two-element total structure is a partial Boolean algebra, with `Bool` itself as the
Boolean algebra extending every set of elements. -/
private theorem bool_isPartialBooleanAlgebra : boolStructure.IsPartialBooleanAlgebra := by
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun S _ =>
    ⟨Set.univ, Set.subset_univ S, trivial, trivial, fun _ _ _ _ _ => trivial, ?_⟩⟩
  refine ⟨(Equiv.Set.univ Bool).booleanAlgebra, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- The identity is a morphism of the two-element structure. -/
private theorem bool_id_isHom : boolStructure.IsHom boolStructure id where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

/-- The identity exhibits the two-element structure as its own quotient collapsing `true` to
`1`: every collapsing morphism factors through it uniquely, by itself. -/
private theorem bool_id_isQuotient :
    boolStructure.IsQuotient (fun b c => b = true ∧ c = boolStructure.one)
      boolStructure id := by
  refine ⟨bool_isPartialBooleanAlgebra, bool_id_isHom, ?_, ?_⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · intro C R _ h hhom _
    exact ⟨h, ⟨hhom, rfl⟩, fun g' ⟨_, heq⟩ => heq⟩

/-- The singleton class containing the two-element structure. -/
private def boolClass : Set (Σ A : Type, PartialBooleanStructure A) :=
  {⟨Bool, boolStructure⟩}

/-- Every member of the singleton class is a partial Boolean algebra. -/
private theorem bool_mem_isPartialBooleanAlgebra :
    ∀ X ∈ boolClass, X.2.IsPartialBooleanAlgebra := by
  intro X hX
  simp only [boolClass, Set.mem_singleton_iff] at hX
  subst hX
  exact bool_isPartialBooleanAlgebra

/-- `0 ≠ 1` in every member of the singleton class. -/
private theorem bool_mem_zero_ne_one : ∀ X ∈ boolClass, X.2.zero ≠ X.2.one := by
  intro X hX
  simp only [boolClass, Set.mem_singleton_iff] at hX
  subst hX
  exact Bool.false_ne_true

/-- The singleton class is closed under collapse: the only element above `0` is `true = 1`,
whose collapse quotient is the identity. -/
private theorem bool_closedUnderCollapse : ClosedUnderCollapse boolClass := by
  intro X hX a hane
  simp only [boolClass, Set.mem_singleton_iff] at hX
  subst hX
  dsimp only at hane ⊢
  cases a with
  | false => exact (hane rfl).elim
  | true => exact ⟨⟨Bool, boolStructure⟩, rfl, id, bool_id_isQuotient⟩

/-- Weak and strong satisfiability coincide on the singleton two-element class. -/
private theorem bool_satWeak_eq_satStrong : satWeak boolClass = satStrong boolClass :=
  satWeak_eq_satStrong_of_closedUnderCollapse _ bool_mem_isPartialBooleanAlgebra
    bool_closedUnderCollapse bool_mem_zero_ne_one

/-- `.var 0` is weakly satisfied in the two-element structure (assign `true`), hence strongly
satisfiable over the singleton class. -/
example : PBAFormula.var 0 ∈ satStrong boolClass := by
  have hweak : PBAFormula.var 0 ∈ satWeak boolClass :=
    ⟨_, rfl, (fun _ => true), true, rfl, Ne.symm Bool.false_ne_true⟩
  rwa [bool_satWeak_eq_satStrong] at hweak

/-- `¬(var 0)` is weakly satisfied in the two-element structure (assign `false`), hence
strongly satisfiable over the singleton class. -/
example : PBAFormula.neg (.var 0) ∈ satStrong boolClass := by
  have hweak : PBAFormula.neg (.var 0) ∈ satWeak boolClass :=
    ⟨_, rfl, (fun _ => false), true, rfl, Ne.symm Bool.false_ne_true⟩
  rwa [bool_satWeak_eq_satStrong] at hweak

/-- `.var 0` is strongly satisfied in the two-element structure (assign `true`), hence
weakly satisfiable over the singleton class. -/
example : PBAFormula.var 0 ∈ satWeak boolClass := by
  have hstrong : PBAFormula.var 0 ∈ satStrong boolClass :=
    ⟨_, rfl, (fun _ => true), rfl⟩
  rwa [← bool_satWeak_eq_satStrong] at hstrong

/-- `.top` is strongly satisfied in the two-element structure, hence weakly satisfiable over
the singleton class. -/
example : PBAFormula.top ∈ satWeak boolClass := by
  have hstrong : PBAFormula.top ∈ satStrong boolClass := ⟨_, rfl, (fun _ => true), rfl⟩
  rwa [← bool_satWeak_eq_satStrong] at hstrong

/-- The four-element total structure on `Bool × Bool`, with all operations componentwise. -/
private def prodStructure : PartialBooleanStructure (Bool × Bool) where
  zero := (false, false)
  one := (true, true)
  commeas _ _ := True
  neg p := (not p.1, not p.2)
  join a b _ := (a.1 || b.1, a.2 || b.2)
  meet a b _ := (a.1 && b.1, a.2 && b.2)

/-- The four-element total structure is a partial Boolean algebra, with `Bool × Bool` itself as
the Boolean algebra extending every set of elements. -/
private theorem prod_isPartialBooleanAlgebra : prodStructure.IsPartialBooleanAlgebra := by
  refine ⟨fun _ => trivial, fun _ _ _ => trivial, fun S _ =>
    ⟨Set.univ, Set.subset_univ S, trivial, trivial, fun _ _ _ _ _ => trivial, ?_⟩⟩
  refine ⟨(Equiv.Set.univ (Bool × Bool)).booleanAlgebra, rfl, rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The first projection is a morphism from the four-element structure to the two-element one. -/
private theorem fst_isHom : prodStructure.IsHom boolStructure Prod.fst where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

/-- The second projection is a morphism from the four-element structure to the two-element one. -/
private theorem snd_isHom : prodStructure.IsHom boolStructure Prod.snd where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

/-- The diagonal embedding of `Bool` into `Bool × Bool`. -/
private def diag : Bool → Bool × Bool := fun b => (b, b)

/-- The diagonal is a morphism from the two-element structure to the four-element one. -/
private theorem diag_isHom : boolStructure.IsHom prodStructure diag where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

/-- The identity is a morphism of the four-element structure. -/
private theorem prod_id_isHom : prodStructure.IsHom prodStructure id where
  map_commeas h := h
  map_zero := rfl
  map_one := rfl
  map_neg _ := rfl
  map_join _ _ _ := rfl
  map_meet _ _ _ := rfl

/-- Morphisms of partial Boolean structures compose. -/
private theorem hom_comp {A B C : Type u} {P : PartialBooleanStructure A}
    {Q : PartialBooleanStructure B} {R : PartialBooleanStructure C}
    {f : A → B} {g : B → C} (hf : P.IsHom Q f) (hg : Q.IsHom R g) :
    P.IsHom R (g ∘ f) where
  map_commeas h := hg.map_commeas (hf.map_commeas h)
  map_zero := by simp only [Function.comp_apply, hf.map_zero, hg.map_zero]
  map_one := by simp only [Function.comp_apply, hf.map_one, hg.map_one]
  map_neg a := by simp only [Function.comp_apply, hf.map_neg, hg.map_neg]
  map_join a b h := by simp only [Function.comp_apply, hf.map_join, hg.map_join]
  map_meet a b h := by simp only [Function.comp_apply, hf.map_meet, hg.map_meet]

/-- In a partial Boolean algebra, `neg 1 = 0` whenever some set carries a Boolean algebra
with the matching `0`, `1` and negation. -/
private theorem neg_one_eq_zero_of {C : Type u} (R : PartialBooleanStructure C) (T : Set C)
    [B : BooleanAlgebra T] (hbot : ((⊥ : T) : C) = R.zero)
    (htop : ((⊤ : T) : C) = R.one)
    (hcompl : ∀ a : T, ((aᶜ : T) : C) = R.neg a) : R.neg R.one = R.zero := by
  have htopc : ((⊤ : T)ᶜ : T) = ⊥ := compl_top
  have h := hcompl (⊤ : T)
  rw [htopc, hbot, htop] at h
  exact h.symm

/-- In any partial Boolean algebra, `neg 1 = 0`, from the complement of `⊤` in the Boolean
algebra extending the empty set. -/
private theorem neg_one_eq_zero {C : Type u} (R : PartialBooleanStructure C)
    (hR : R.IsPartialBooleanAlgebra) : R.neg R.one = R.zero := by
  obtain ⟨-, -, hext⟩ := hR
  obtain ⟨T, -, -, -, -, B, hbot, htop, hcompl, -, -⟩ :=
    hext ∅ (Set.pairwise_empty _)
  exact neg_one_eq_zero_of R T (B := B) hbot htop hcompl

/-- Collapsing `(true, false)` to `1` in the four-element structure is given by the first
projection: a collapsing morphism sends `(true, false)` to `1` and hence `(false, true)` to `0`,
so it factors uniquely through `Prod.fst` via the diagonal. -/
private theorem fst_collapse_isQuotient :
    prodStructure.IsQuotient (fun b c => b = (true, false) ∧ c = prodStructure.one)
      boolStructure Prod.fst := by
  refine ⟨bool_isPartialBooleanAlgebra, fst_isHom, ?_, ?_⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · intro C R hR h hhom hresp
    have hcollapse : h (true, false) = h prodStructure.one :=
      hresp (true, false) prodStructure.one ⟨rfl, rfl⟩
    have htf : h (true, false) = R.one := hcollapse.trans hhom.map_one
    have hft : h (false, true) = R.zero := by
      have hneg : (false, true) = prodStructure.neg (true, false) := rfl
      rw [hneg, hhom.map_neg, htf]
      exact neg_one_eq_zero R hR
    have hdiag : boolStructure.IsHom R (h ∘ diag) := hom_comp diag_isHom hhom
    have hfac : (h ∘ diag) ∘ Prod.fst = h := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · rfl
      · change h prodStructure.zero = h (false, true)
        rw [hhom.map_zero, hft]
      · change h prodStructure.one = h (true, false)
        rw [hhom.map_one, htf]
      · rfl
    refine ⟨h ∘ diag, ⟨hdiag, hfac⟩, ?_⟩
    intro g' hg'
    obtain ⟨-, heq⟩ := hg'
    funext b
    cases b
    · have h1 : g' false = h (false, false) := congrFun heq (false, false)
      change g' false = h (false, false)
      exact h1
    · have h1 : g' true = h (true, true) := congrFun heq (true, true)
      change g' true = h (true, true)
      exact h1

/-- Collapsing `(false, true)` to `1` in the four-element structure is given by the second
projection, symmetrically to the first. -/
private theorem snd_collapse_isQuotient :
    prodStructure.IsQuotient (fun b c => b = (false, true) ∧ c = prodStructure.one)
      boolStructure Prod.snd := by
  refine ⟨bool_isPartialBooleanAlgebra, snd_isHom, ?_, ?_⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · intro C R hR h hhom hresp
    have hcollapse : h (false, true) = h prodStructure.one :=
      hresp (false, true) prodStructure.one ⟨rfl, rfl⟩
    have hft : h (false, true) = R.one := hcollapse.trans hhom.map_one
    have htf : h (true, false) = R.zero := by
      have hneg : (true, false) = prodStructure.neg (false, true) := rfl
      rw [hneg, hhom.map_neg, hft]
      exact neg_one_eq_zero R hR
    have hdiag : boolStructure.IsHom R (h ∘ diag) := hom_comp diag_isHom hhom
    have hfac : (h ∘ diag) ∘ Prod.snd = h := by
      funext p
      rcases p with ⟨a, b⟩
      cases a <;> cases b
      · rfl
      · change h prodStructure.one = h (false, true)
        rw [hhom.map_one, hft]
      · change h prodStructure.zero = h (true, false)
        rw [hhom.map_zero, htf]
      · rfl
    refine ⟨h ∘ diag, ⟨hdiag, hfac⟩, ?_⟩
    intro g' hg'
    obtain ⟨-, heq⟩ := hg'
    funext b
    cases b
    · have h1 : g' false = h (false, false) := congrFun heq (false, false)
      change g' false = h (false, false)
      exact h1
    · have h1 : g' true = h (true, true) := congrFun heq (true, true)
      change g' true = h (true, true)
      exact h1

/-- The identity exhibits the four-element structure as its own quotient collapsing `(true, true)`
to `1`: every collapsing morphism factors through it uniquely, by itself. -/
private theorem prod_id_collapse_isQuotient :
    prodStructure.IsQuotient (fun b c => b = (true, true) ∧ c = prodStructure.one)
      prodStructure id := by
  refine ⟨prod_isPartialBooleanAlgebra, prod_id_isHom, ?_, ?_⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · intro C R _ h hhom _
    exact ⟨h, ⟨hhom, rfl⟩, fun g' ⟨_, heq⟩ => heq⟩

/-- The class containing the two-element and the four-element structures. -/
private def pairClass : Set (Σ A : Type, PartialBooleanStructure A) :=
  {⟨Bool, boolStructure⟩, ⟨Bool × Bool, prodStructure⟩}

/-- Every member of the pair class is a partial Boolean algebra. -/
private theorem pair_mem_isPartialBooleanAlgebra :
    ∀ X ∈ pairClass, X.2.IsPartialBooleanAlgebra := by
  intro X hX
  simp only [pairClass, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl
  · exact bool_isPartialBooleanAlgebra
  · exact prod_isPartialBooleanAlgebra

/-- `0 ≠ 1` in every member of the pair class. -/
private theorem pair_mem_zero_ne_one : ∀ X ∈ pairClass, X.2.zero ≠ X.2.one := by
  intro X hX
  simp only [pairClass, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl
  · exact Bool.false_ne_true
  · decide

/-- The pair class is closed under collapse: collapsing in the two-element member is the identity,
while collapsing `(false, true)` or `(true, false)` in the four-element member projects to the
two-element structure and collapsing `(true, true)` is the identity. -/
private theorem pair_closedUnderCollapse : ClosedUnderCollapse pairClass := by
  intro X hX a hane
  simp only [pairClass, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl
  · dsimp only at hane ⊢
    cases a with
    | false => exact (hane rfl).elim
    | true =>
      exact ⟨⟨Bool, boolStructure⟩, Set.mem_insert _ _, id, bool_id_isQuotient⟩
  · dsimp only at hane ⊢
    rcases a with ⟨a1, a2⟩
    cases a1 <;> cases a2
    · exact (hane rfl).elim
    · exact ⟨⟨Bool, boolStructure⟩, Set.mem_insert _ _, Prod.snd,
        snd_collapse_isQuotient⟩
    · exact ⟨⟨Bool, boolStructure⟩, Set.mem_insert _ _, Prod.fst,
        fst_collapse_isQuotient⟩
    · exact ⟨⟨Bool × Bool, prodStructure⟩, Set.mem_insert_of_mem _ rfl, id,
        prod_id_collapse_isQuotient⟩

/-- Weak and strong satisfiability coincide on the pair class. -/
private theorem pair_satWeak_eq_satStrong : satWeak pairClass = satStrong pairClass :=
  satWeak_eq_satStrong_of_closedUnderCollapse _ pair_mem_isPartialBooleanAlgebra
    pair_closedUnderCollapse pair_mem_zero_ne_one

/-- `.var 0` takes the intermediate value `(true, false)` in the four-element structure, so it is
weakly satisfied there and hence strongly satisfiable over the pair class. -/
example : PBAFormula.var 0 ∈ satStrong pairClass := by
  have hweak : PBAFormula.var 0 ∈ satWeak pairClass :=
    ⟨⟨Bool × Bool, prodStructure⟩, Set.mem_insert_of_mem _ rfl, (fun _ => (true, false)),
      (true, false), rfl, by decide⟩
  rwa [pair_satWeak_eq_satStrong] at hweak

/-- `¬(var 0)` takes the intermediate value `(true, false)` in the four-element structure, so it is
weakly satisfied there and hence strongly satisfiable over the pair class. -/
example : PBAFormula.neg (.var 0) ∈ satStrong pairClass := by
  have hweak : PBAFormula.neg (.var 0) ∈ satWeak pairClass :=
    ⟨⟨Bool × Bool, prodStructure⟩, Set.mem_insert_of_mem _ rfl, (fun _ => (false, true)),
      (true, false), rfl, by decide⟩
  rwa [pair_satWeak_eq_satStrong] at hweak

/-- `.var 0` takes the intermediate value `(false, true)` in the four-element structure, so it is
weakly satisfied there and hence strongly satisfiable over the pair class. -/
example : PBAFormula.var 0 ∈ satStrong pairClass := by
  have hweak : PBAFormula.var 0 ∈ satWeak pairClass :=
    ⟨⟨Bool × Bool, prodStructure⟩, Set.mem_insert_of_mem _ rfl, (fun _ => (false, true)),
      (false, true), rfl, by decide⟩
  rwa [pair_satWeak_eq_satStrong] at hweak

/-- `.var 0` is strongly satisfied in the two-element member (assign `true`), hence weakly
satisfiable over the pair class. -/
example : PBAFormula.var 0 ∈ satWeak pairClass := by
  have hstrong : PBAFormula.var 0 ∈ satStrong pairClass :=
    ⟨⟨Bool, boolStructure⟩, Set.mem_insert _ _, (fun _ => true), rfl⟩
  rwa [← pair_satWeak_eq_satStrong] at hstrong

end MathlibExtTest.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse
