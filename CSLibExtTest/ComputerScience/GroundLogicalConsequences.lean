/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.GroundLogicalConsequences
public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalAnswerSets
public import Mathlib.ModelTheory.Satisfiability

/-!
# Tests for ground logical consequences of a definite program

Concrete instance with constants `c₁`, `c₂`, `c₃`, predicates `p`, `q`,
facts `p(c₁)`, `p(c₂)` and rule `q(X) ← p(X)` over `Fin 1`.
Exercises all three parts of `groundConsequences_characterization`:
ground instances through substitutions give `q(c₁)` and `q(c₂)`,
and the non-derivable atom `p(c₃)` is excluded by a Herbrand model
to show it is not a logical consequence via part 3.

## References

- *Definite programs*, lecture handout for CSE 505, 29 October 2008.
- H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*,
  Lecture 5 of Foundations of Logic Programming, TU Dresden, 2026.
- M. H. van Emden and R. A. Kowalski, The semantics of predicate logic as a
  programming language, *J. ACM* 23(4) (1976), 733–742.
- J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987.
-/

namespace CSLibExtTest.ComputerScience.GroundLogicalConsequences

open FirstOrder FirstOrder.Language Cslib.LogicProgramming

public inductive TestConst where
  | c1 | c2 | c3

public inductive TestRel where
  | p | q

public abbrev testLang : Language where
  Functions := fun n ↦ match n with | 0 => TestConst | _ => Empty
  Relations := fun n ↦ match n with | 1 => TestRel | _ => Empty

public def c₁ : testLang.Constants := TestConst.c1
public def c₂ : testLang.Constants := TestConst.c2
public def c₃ : testLang.Constants := TestConst.c3
public def pRel : testLang.Relations 1 := TestRel.p
public def qRel : testLang.Relations 1 := TestRel.q

public def atom_p1 : RuleAtom testLang Empty := ⟨1, pRel, fun _ ↦ c₁.term⟩
public def atom_p2 : RuleAtom testLang Empty := ⟨1, pRel, fun _ ↦ c₂.term⟩
public def atom_p3 : RuleAtom testLang Empty := ⟨1, pRel, fun _ ↦ c₃.term⟩
public def atom_q1 : RuleAtom testLang Empty := ⟨1, qRel, fun _ ↦ c₁.term⟩
public def atom_q2 : RuleAtom testLang Empty := ⟨1, qRel, fun _ ↦ c₂.term⟩
public def atom_q3 : RuleAtom testLang Empty := ⟨1, qRel, fun _ ↦ c₃.term⟩

public def fact_p1_head : RuleAtom testLang (Fin 0) := ⟨1, pRel, fun _ ↦ c₁.term⟩
public def fact_p2_head : RuleAtom testLang (Fin 0) := ⟨1, pRel, fun _ ↦ c₂.term⟩
public def rule_q_head : RuleAtom testLang (Fin 1) := ⟨1, qRel, fun _ ↦ Term.var ⟨0, by decide⟩⟩
public def rule_p_body : RuleAtom testLang (Fin 1) := ⟨1, pRel, fun _ ↦ Term.var ⟨0, by decide⟩⟩

public def fact_p1 : DefiniteClause (RuleAtom testLang (Fin 0)) := ⟨fact_p1_head, []⟩
public def fact_p2 : DefiniteClause (RuleAtom testLang (Fin 0)) := ⟨fact_p2_head, []⟩
public def rule_q : DefiniteClause (RuleAtom testLang (Fin 1)) := ⟨rule_q_head, [rule_p_body]⟩

public def testProg : Set (Σ n : ℕ, DefiniteClause (RuleAtom testLang (Fin n))) :=
  {⟨0, fact_p1⟩, ⟨0, fact_p2⟩, ⟨1, rule_q⟩}

public instance : Nonempty testLang.Constants := ⟨c₁⟩

theorem const_term_subst (c : testLang.Constants) (σ : Fin 0 → testLang.Term Empty) :
    (c.term : testLang.Term (Fin 0)).subst σ = c.term := by
  simp only [Constants.term, Term.subst]
  congr 1
  funext i
  exact Fin.elim0 i

theorem fact_p1_ground (σ : Fin 0 → testLang.Term Empty) :
    fact_p1.groundInstance σ = ⟨atom_p1, []⟩ := by
  simp only [fact_p1, DefiniteClause.groundInstance, fact_p1_head, atom_p1,
    RuleAtom.subst]
  congr 1
  · congr 1
    funext i
    exact const_term_subst c₁ σ

theorem fact_p2_ground (σ : Fin 0 → testLang.Term Empty) :
    fact_p2.groundInstance σ = ⟨atom_p2, []⟩ := by
  simp only [fact_p2, DefiniteClause.groundInstance, fact_p2_head, atom_p2,
    RuleAtom.subst]
  congr 1
  · congr 1
    funext i
    exact const_term_subst c₂ σ

theorem rule_q1_ground :
    rule_q.groundInstance (fun _ ↦ c₁.term) = ⟨atom_q1, [atom_p1]⟩ := rfl

theorem rule_q2_ground :
    rule_q.groundInstance (fun _ ↦ c₂.term) = ⟨atom_q2, [atom_p2]⟩ := rfl

theorem rule_q3_ground :
    rule_q.groundInstance (fun _ ↦ c₃.term) = ⟨atom_q3, [atom_p3]⟩ := rfl

theorem mem_fact_p1 :
    (⟨atom_p1, []⟩ : DefiniteClause (RuleAtom testLang Empty)) ∈
      groundInstances testProg :=
  ⟨⟨0, fact_p1⟩, by simp [testProg], Fin.elim0, fact_p1_ground _⟩

theorem mem_fact_p2 :
    (⟨atom_p2, []⟩ : DefiniteClause (RuleAtom testLang Empty)) ∈
      groundInstances testProg :=
  ⟨⟨0, fact_p2⟩, by simp [testProg], Fin.elim0, fact_p2_ground _⟩

theorem mem_rule_q1 :
    (⟨atom_q1, [atom_p1]⟩ : DefiniteClause (RuleAtom testLang Empty)) ∈
      groundInstances testProg :=
  ⟨⟨1, rule_q⟩, by simp [testProg], fun _ ↦ c₁.term, rule_q1_ground⟩

theorem mem_rule_q2 :
    (⟨atom_q2, [atom_p2]⟩ : DefiniteClause (RuleAtom testLang Empty)) ∈
      groundInstances testProg :=
  ⟨⟨1, rule_q⟩, by simp [testProg], fun _ ↦ c₂.term, rule_q2_ground⟩

theorem mem_rule_q3 :
    (⟨atom_q3, [atom_p3]⟩ : DefiniteClause (RuleAtom testLang Empty)) ∈
      groundInstances testProg :=
  ⟨⟨1, rule_q⟩, by simp [testProg], fun _ ↦ c₃.term, rule_q3_ground⟩

public theorem p1_consequence : programTheory testProg ⊨ᵇ atom_p1.toFormula := by
  have h1 := (groundConsequences_characterization testProg).1
  apply h1
  intro I hI
  have h := hI _ mem_fact_p1 (by simp)
  simpa using h

public theorem p2_consequence : programTheory testProg ⊨ᵇ atom_p2.toFormula := by
  have h1 := (groundConsequences_characterization testProg).1
  apply h1
  intro I hI
  have h := hI _ mem_fact_p2 (by simp)
  simpa using h

theorem q1_mem_all_models (I : Set (RuleAtom testLang Empty))
    (hI : IsModel (groundInstances testProg) I) : atom_q1 ∈ I := by
  have hp1 : atom_p1 ∈ I := by
    have h := hI _ mem_fact_p1 (by simp)
    simpa using h
  have hbody : ∀ b ∈ ([atom_p1] : List (RuleAtom testLang Empty)), b ∈ I := by
    intro b hb
    simp at hb
    subst hb
    exact hp1
  have h := hI _ mem_rule_q1 hbody
  simpa using h

public theorem q1_consequence : programTheory testProg ⊨ᵇ atom_q1.toFormula := by
  have h1 := (groundConsequences_characterization testProg).1
  apply h1
  exact q1_mem_all_models

theorem q1_in_leastModel : atom_q1 ∈ leastModel (groundInstances testProg) := by
  have hLeast := (leastModel_characterization (groundInstances testProg)).2.1
  exact q1_mem_all_models _ hLeast.1

public theorem q1_consequence_via_part2 : programTheory testProg ⊨ᵇ atom_q1.toFormula :=
  (groundConsequences_characterization testProg).2.1 _ q1_in_leastModel

public theorem q2_consequence : programTheory testProg ⊨ᵇ atom_q2.toFormula := by
  have h1 := (groundConsequences_characterization testProg).1
  apply h1
  intro I hI
  have hp2 : atom_p2 ∈ I := by
    have h := hI _ mem_fact_p2 (by simp)
    simpa using h
  have hbody : ∀ b ∈ ([atom_p2] : List (RuleAtom testLang Empty)), b ∈ I := by
    intro b hb
    simp at hb
    subst hb
    exact hp2
  have h := hI _ mem_rule_q2 hbody
  simpa using h

public def modelExcl : Set (RuleAtom testLang Empty) :=
  {atom_p1, atom_p2, atom_q1, atom_q2}

public def constTag : TestConst → Nat
  | .c1 => 0
  | .c2 => 1
  | .c3 => 2

public def termTag : testLang.Term Empty → Nat
  | .var e => Empty.elim e
  | .func (l := 0) f _ => constTag f
  | .func (l := _ + 1) f _ => Empty.elim f

public def atomTag : RuleAtom testLang Empty → Nat
  | ⟨1, _, args⟩ => termTag (args 0)
  | ⟨0, _, _⟩ => 0
  | ⟨_ + 2, _, _⟩ => 0

theorem atomTag_p1 : atomTag atom_p1 = 0 := rfl
theorem atomTag_p2 : atomTag atom_p2 = 1 := rfl
theorem atomTag_p3 : atomTag atom_p3 = 2 := rfl
theorem atomTag_q1 : atomTag atom_q1 = 0 := rfl
theorem atomTag_q2 : atomTag atom_q2 = 1 := rfl
theorem atomTag_q3 : atomTag atom_q3 = 2 := rfl

theorem p3_ne_p1 : atom_p3 ≠ atom_p1 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_p3, atomTag_p1] at h2
  cases h2

theorem p3_ne_p2 : atom_p3 ≠ atom_p2 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_p3, atomTag_p2] at h2
  cases h2

theorem p3_ne_q1 : atom_p3 ≠ atom_q1 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_p3, atomTag_q1] at h2
  cases h2

theorem p3_ne_q2 : atom_p3 ≠ atom_q2 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_p3, atomTag_q2] at h2
  cases h2

theorem p3_notin_modelExcl : atom_p3 ∉ modelExcl := by
  simp [modelExcl, p3_ne_p1, p3_ne_p2, p3_ne_q1, p3_ne_q2]

theorem q3_ne_p1 : atom_q3 ≠ atom_p1 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_q3, atomTag_p1] at h2
  cases h2

theorem q3_ne_p2 : atom_q3 ≠ atom_p2 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_q3, atomTag_p2] at h2
  cases h2

theorem q3_ne_q1 : atom_q3 ≠ atom_q1 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_q3, atomTag_q1] at h2
  cases h2

theorem q3_ne_q2 : atom_q3 ≠ atom_q2 := by
  intro h
  have h2 := congrArg atomTag h
  simp only [atomTag_q3, atomTag_q2] at h2
  cases h2

theorem q3_notin_modelExcl : atom_q3 ∉ modelExcl := by
  simp [modelExcl, q3_ne_p1, q3_ne_p2, q3_ne_q1, q3_ne_q2]

theorem term_enum (t : testLang.Term Empty) :
    t = c₁.term ∨ t = c₂.term ∨ t = c₃.term := by
  cases t with
  | var e => exact Empty.elim e
  | func f ts =>
    rename_i l
    cases l with
    | zero =>
      cases f with
      | c1 =>
        left
        simp only [c₁, Constants.term]
        congr 1
        funext i
        exact Fin.elim0 i
      | c2 =>
        right
        left
        simp only [c₂, Constants.term]
        congr 1
        funext i
        exact Fin.elim0 i
      | c3 =>
        right
        right
        simp only [c₃, Constants.term]
        congr 1
        funext i
        exact Fin.elim0 i
    | succ n => exact Empty.elim f

theorem modelExcl_isModel : IsModel (groundInstances testProg) modelExcl := by
  intro c hc hbody
  obtain ⟨d, hdP, σ, rfl⟩ := hc
  simp only [testProg, Set.mem_insert_iff, Set.mem_singleton_iff] at hdP
  cases hdP with
  | inl h =>
    subst h
    have hEq := fact_p1_ground σ
    have hHead : (fact_p1.groundInstance σ).head = atom_p1 := by rw [hEq]
    rw [hHead]
    simp [modelExcl]
  | inr h =>
    cases h with
    | inl h =>
      subst h
      have hEq := fact_p2_ground σ
      have hHead : (fact_p2.groundInstance σ).head = atom_p2 := by rw [hEq]
      rw [hHead]
      simp [modelExcl]
    | inr h =>
      subst h
      have hTerm : σ 0 = c₁.term ∨ σ 0 = c₂.term ∨ σ 0 = c₃.term := term_enum (σ 0)
      have hσ : σ = fun _ ↦ σ 0 := by
        funext i
        congr 1
        exact Subsingleton.elim i 0
      cases hTerm with
      | inl h1 =>
        rw [h1] at hσ
        subst hσ
        have hEq := rule_q1_ground
        have hHead : (rule_q.groundInstance (fun _ ↦ c₁.term)).head = atom_q1 := by
          rw [hEq]
        rw [hHead]
        simp [modelExcl]
      | inr h =>
        cases h with
        | inl h2 =>
          rw [h2] at hσ
          subst hσ
          have hEq := rule_q2_ground
          have hHead : (rule_q.groundInstance (fun _ ↦ c₂.term)).head = atom_q2 := by
            rw [hEq]
          rw [hHead]
          simp [modelExcl]
        | inr h3 =>
          rw [h3] at hσ
          subst hσ
          have hEq := rule_q3_ground
          have hBodyEq : (rule_q.groundInstance (fun _ ↦ c₃.term)).body = [atom_p3] := by
            rw [hEq]
          have hmem : atom_p3 ∈ modelExcl := by
            have hIn : atom_p3 ∈ (rule_q.groundInstance (fun _ ↦ c₃.term)).body := by
              rw [hBodyEq]
              simp
            exact hbody _ hIn
          exact False.elim (p3_notin_modelExcl hmem)

public theorem p3_not_consequence : ¬ programTheory testProg ⊨ᵇ atom_p3.toFormula := by
  have heq := (groundConsequences_characterization testProg).2.2
  have hLeast := (leastModel_characterization (groundInstances testProg)).2.1
  have hmem : modelExcl ∈ {I : Set (RuleAtom testLang Empty) |
      IsModel (groundInstances testProg) I} := modelExcl_isModel
  have hSub : leastModel (groundInstances testProg) ⊆ modelExcl := hLeast.2 hmem
  intro hConseq
  have hMemLeast : atom_p3 ∈ leastModel (groundInstances testProg) := by
    rw [heq]
    simp only [Set.mem_ofPred_eq]
    exact hConseq
  exact p3_notin_modelExcl (hSub hMemLeast)

public theorem q3_not_consequence : ¬ programTheory testProg ⊨ᵇ atom_q3.toFormula := by
  have heq := (groundConsequences_characterization testProg).2.2
  have hLeast := (leastModel_characterization (groundInstances testProg)).2.1
  have hmem : modelExcl ∈ {I : Set (RuleAtom testLang Empty) |
      IsModel (groundInstances testProg) I} := modelExcl_isModel
  have hSub : leastModel (groundInstances testProg) ⊆ modelExcl := hLeast.2 hmem
  intro hConseq
  have hMemLeast : atom_q3 ∈ leastModel (groundInstances testProg) := by
    rw [heq]
    simp only [Set.mem_ofPred_eq]
    exact hConseq
  exact q3_notin_modelExcl (hSub hMemLeast)

theorem atom_enum (A : RuleAtom testLang Empty) :
    A = atom_p1 ∨ A = atom_p2 ∨ A = atom_p3 ∨
      A = atom_q1 ∨ A = atom_q2 ∨ A = atom_q3 := by
  cases A with
  | mk arity rel args =>
    cases arity with
    | zero => exact Empty.elim rel
    | succ n =>
      cases n with
      | zero =>
        cases rel with
        | p =>
          have hTerm : args 0 = c₁.term ∨ args 0 = c₂.term ∨ args 0 = c₃.term :=
            term_enum (args 0)
          have hArgs : args = fun _ ↦ args 0 := by
            funext i
            congr 1
            have hval : i.val = 0 := by omega
            exact Fin.ext hval
          cases hTerm with
          | inl h1 =>
            left
            simp only [atom_p1, pRel]
            congr 1
            rw [hArgs, h1]
          | inr h =>
            cases h with
            | inl h2 =>
              right
              left
              simp only [atom_p2, pRel]
              congr 1
              rw [hArgs, h2]
            | inr h3 =>
              right
              right
              left
              simp only [atom_p3, pRel]
              congr 1
              rw [hArgs, h3]
        | q =>
          have hTerm : args 0 = c₁.term ∨ args 0 = c₂.term ∨ args 0 = c₃.term :=
            term_enum (args 0)
          have hArgs : args = fun _ ↦ args 0 := by
            funext i
            congr 1
            have hval : i.val = 0 := by omega
            exact Fin.ext hval
          cases hTerm with
          | inl h1 =>
            right
            right
            right
            left
            simp only [atom_q1, qRel]
            congr 1
            rw [hArgs, h1]
          | inr h =>
            cases h with
            | inl h2 =>
              right
              right
              right
              right
              left
              simp only [atom_q2, qRel]
              congr 1
              rw [hArgs, h2]
            | inr h3 =>
              right
              right
              right
              right
              right
              simp only [atom_q3, qRel]
              congr 1
              rw [hArgs, h3]
      | succ m => exact Empty.elim rel

public theorem consequences_eq :
    leastModel (groundInstances testProg) = {atom_p1, atom_p2, atom_q1, atom_q2} := by
  have heq := (groundConsequences_characterization testProg).2.2
  rw [heq]
  apply Set.ext
  intro A
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hConseq
    cases atom_enum A with
    | inl h =>
      subst h
      simp
    | inr h =>
      cases h with
      | inl h =>
        subst h
        simp
      | inr h =>
        cases h with
        | inl h =>
          subst h
          exact False.elim (p3_not_consequence hConseq)
        | inr h =>
          cases h with
          | inl h =>
            subst h
            simp
          | inr h =>
            cases h with
            | inl h =>
              subst h
              simp
            | inr h =>
              subst h
              exact False.elim (q3_not_consequence hConseq)
  · intro hMem
    cases hMem with
    | inl h =>
      subst h
      exact p1_consequence
    | inr h =>
      cases h with
      | inl h =>
        subst h
        exact p2_consequence
      | inr h =>
        cases h with
        | inl h =>
          subst h
          exact q1_consequence
        | inr h =>
          subst h
          exact q2_consequence


end CSLibExtTest.ComputerScience.GroundLogicalConsequences
