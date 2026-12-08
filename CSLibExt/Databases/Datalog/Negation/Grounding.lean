/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.Datalog.Negation.Syntax
public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sections

@[expose] public section

/-!
# Grounding of signed Datalog programs over an exact finite domain

The exact finite domain of a program and input instance, enumeration of finite
sets of naturals, local value assignments of a rule, evaluation under a global
assignment, and grounding into `Cslib.LogicProgramming.GroundRule`.

## Main definitions

- `domain`: the exact finite domain of a program and input instance.
- `DList`: a computable list of the elements of a finite set of naturals.
- `SRule.varList`, `assignOfAux`, `assignOf`, `SRule.localAssigns`: local
  assignments into a finite set.
- `SRule.headFact`, `SRule.posFacts`, `SRule.negFacts`, `Lit.eqCheck`,
  `SRule.eqHolds`: evaluated facts and the equality check.
- `SRule.groundAt`, `SProgram.ground`: grounding into the ground API.

## Main results

- `mem_domain`: membership in the exact domain.
- `mem_DList`: membership in the enumeration list.
- `mem_localAssigns`: membership in the local assignments.
- `mem_localAssigns_vars_mem`, `exists_localAssigns_agree`: enumeration coverage.
- `term_eval_congr_var`, `lit_vars_mem_pos`, `lit_vars_mem_neg`,
  `lit_vars_mem_eq_left`, `lit_vars_mem_eq_right`, `lit_vars_subset`: variable lifting.
- `SRule.headFact_congr`, `SRule.posFacts_congr`, `SRule.negFacts_congr`,
  `SRule.eqHolds_congr`, `SRule.groundAt_congr`: congruence of evaluation.
- `SRule.localAssigns_empty_vars_nil`, `SRule.localAssigns_empty_vars_ne_nil`:
  empty domain behaviour.
- `mem_ground`: membership in the grounded program.
- `negFacts_eq_empty_of_negFree`, `ground_isDefinite_of_negFree`: negation-free grounding.
- `head_entries_mem`, `lit_entries_mem`: grounded entries lie in the domain.

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Sections 12.2 and 12.3.
-/

namespace Cslib.Databases.Datalog.Negation

open Cslib.Databases.ConjunctiveQueries
open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The exact domain of a program and input: tuple entries of `I` plus constants of `P`. -/
def domain (P : SProgram) (I : Finset Fact) : Finset ℕ :=
  (I.biUnion fun f => f.2.toFinset) ∪ P.consts.toFinset

/-- Membership in `domain`: an entry of some input tuple, or a constant of `P`. -/
theorem mem_domain (P : SProgram) (I : Finset Fact) (c : ℕ) :
    c ∈ domain P I ↔ (∃ f ∈ I, c ∈ f.2) ∨ c ∈ P.consts := by
  simp [domain, List.mem_toFinset]

/-- Computable list of the elements of a finite set of naturals. -/
def DList (D : Finset ℕ) : List ℕ := D.sort (· ≤ ·)

/-- Membership in `DList` is membership in `D`. -/
theorem mem_DList (D : Finset ℕ) (c : ℕ) : c ∈ DList D ↔ c ∈ D := by
  simp [DList]

/-- Deduplicated occurring variables of a rule. -/
def SRule.varList (R : SRule) : List ℕ := R.vars.dedup

/-- Lookup of a variable in parallel variable/value lists, with default `0`. -/
def assignOfAux : List ℕ → List ℕ → ℕ → ℕ
  | [], _ => fun _ => 0
  | _, [] => fun _ => 0
  | u :: us, x :: xs => fun v => if v = u then x else assignOfAux us xs v

/-- A global assignment built from parallel variable/value lists. -/
def assignOf (vs xs : List ℕ) : Assign := fun v => assignOfAux vs xs v

/-- Local assignments of a rule into `D`: value lists over `D` for `varList`. -/
def SRule.localAssigns (R : SRule) (D : Finset ℕ) : List Assign :=
  ((List.replicate R.varList.length (DList D)).sections).map (assignOf R.varList)

/-- Membership in `localAssigns` is membership in the `map` over sections. -/
theorem mem_localAssigns (R : SRule) (D : Finset ℕ) (a : Assign) :
    a ∈ R.localAssigns D ↔
      ∃ xs ∈ (List.replicate R.varList.length (DList D)).sections,
        assignOf R.varList xs = a := by
  simp only [SRule.localAssigns, List.mem_map]

/-- The head fact of a rule under a global assignment. -/
def SRule.headFact (R : SRule) (σ : Assign) : Fact :=
  (R.rel, R.head.map (Term.eval σ))

/-- The evaluated positive literal facts of a rule. -/
def SRule.posFacts (R : SRule) (σ : Assign) : Finset Fact :=
  (R.body.filterMap fun l => match l with
    | .pos r ts => some (r, ts.map (Term.eval σ)) | _ => none).toFinset

/-- The evaluated negative literal facts of a rule. -/
def SRule.negFacts (R : SRule) (σ : Assign) : Finset Fact :=
  (R.body.filterMap fun l => match l with
    | .neg r ts => some (r, ts.map (Term.eval σ)) | _ => none).toFinset

/-- Boolean check of one literal under `σ`: true for relational literals, and
decided term equality for an equality literal. -/
def Lit.eqCheck (l : Lit) (σ : Assign) : Bool :=
  match l with
  | .pos _ _ => true
  | .neg _ _ => true
  | .eq s t => decide (Term.eval σ s = Term.eval σ t)

/-- All equality literals of a rule hold under the assignment, as a bounded check. -/
def SRule.eqHolds (R : SRule) (σ : Assign) : Prop :=
  ∀ l ∈ R.body, Lit.eqCheck l σ = true

instance (R : SRule) (σ : Assign) : Decidable (R.eqHolds σ) :=
  inferInstanceAs (Decidable (∀ l ∈ R.body, Lit.eqCheck l σ = true))

/-- The ground rule of `R` under a global assignment. -/
def SRule.groundAt (R : SRule) (σ : Assign) : Cslib.LogicProgramming.GroundRule Fact where
  head := R.headFact σ
  pos := R.posFacts σ
  neg := R.negFacts σ

/-- The grounded program over `D`: kept groundings with all equalities holding. -/
def SProgram.ground (P : SProgram) (D : Finset ℕ) :
    Cslib.LogicProgramming.NormalProgram Fact :=
  (P.flatMap fun R => (R.localAssigns D).filterMap fun σ =>
    if R.eqHolds σ then some (R.groundAt σ) else none).toFinset

/-- Membership in `varList` is membership in `vars`. -/
private theorem mem_varList (R : SRule) (v : ℕ) : v ∈ R.varList ↔ v ∈ R.vars := by
  simp [SRule.varList, List.mem_dedup]

/-- Lookup returns the paired value at a member of the variable list. -/
private theorem assignOfAux_mem (vs xs : List ℕ) (v : ℕ) (hv : v ∈ vs)
    (hlen : vs.length = xs.length) :
    assignOfAux vs xs v ∈ xs := by
  induction vs generalizing xs with
  | nil => exact (List.not_mem_nil hv).elim
  | cons u us ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [assignOfAux]
      by_cases heq : v = u
      · subst heq
        simp
      · simp only [heq, ite_false]
        apply List.mem_cons.mpr
        apply Or.inr
        apply ih
        · have hmem := List.mem_cons.mp hv
          cases hmem with
          | inl h => exact absurd h heq
          | inr h => exact h
        · simpa using hlen

/-- The pointwise `Forall₂` over arbitrary member lists stays inside `D`. -/
private theorem forall2_mem_D (D : Finset ℕ) (xs : List ℕ) (Ys : List (List ℕ))
    (h : List.Forall₂ (· ∈ ·) xs Ys)
    (hall : ∀ Y ∈ Ys, ∀ c ∈ Y, c ∈ D) (c : ℕ) (hc : c ∈ xs) :
    c ∈ D := by
  induction h with
  | nil => exact (List.not_mem_nil hc).elim
  | cons hmem _ ih =>
    have hcCons := List.mem_cons.mp hc
    cases hcCons with
    | inl hEq =>
      subst hEq
      exact hall _ (List.mem_cons.mpr (Or.inl rfl)) _ hmem
    | inr hTail =>
      exact ih (fun Y hY c hcY => hall Y (List.mem_cons.mpr (Or.inr hY)) c hcY) hTail

/-- The assigned value list over `DList D` stays inside `D`. -/
private theorem sections_mem_D (D : Finset ℕ) (n : ℕ) (xs : List ℕ)
    (hxs : xs ∈ (List.replicate n (DList D)).sections) (c : ℕ) (hc : c ∈ xs) :
    c ∈ D := by
  have h2 : List.Forall₂ (· ∈ ·) xs (List.replicate n (DList D)) :=
    List.mem_sections.mp hxs
  apply forall2_mem_D D xs _ h2 _ c hc
  intro Y hY c hcY
  have hYr : Y = DList D := List.eq_of_mem_replicate hY
  rw [hYr] at hcY
  exact (mem_DList D c).mp hcY

/-- Every local assignment sends every occurring variable into `D`. -/
theorem mem_localAssigns_vars_mem (R : SRule) (D : Finset ℕ) (a : Assign)
    (ha : a ∈ R.localAssigns D) (v : ℕ) (hv : v ∈ R.vars) : a v ∈ D := by
  rw [mem_localAssigns] at ha
  obtain ⟨xs, hxs, rfl⟩ := ha
  have hvm : v ∈ R.varList := (mem_varList R v).mpr hv
  have h2 : List.Forall₂ (· ∈ ·) xs (List.replicate R.varList.length (DList D)) :=
    List.mem_sections.mp hxs
  have hL := List.Forall₂.length_eq h2
  simp only [List.length_replicate] at hL
  have hlen : R.varList.length = xs.length := hL.symm
  have hmem : assignOfAux R.varList xs v ∈ xs :=
    assignOfAux_mem R.varList xs v hvm hlen
  change assignOf R.varList xs v ∈ D
  have heq : assignOf R.varList xs v = assignOfAux R.varList xs v := rfl
  rw [heq]
  exact sections_mem_D D _ xs hxs _ hmem

/-- The pointwise map of `σ` lies in the sections over `DList D`. -/
private theorem map_mem_sections (D : Finset ℕ) (vs : List ℕ) (σ : Assign)
    (hσ : ∀ v ∈ vs, σ v ∈ D) :
    vs.map σ ∈ (List.replicate vs.length (DList D)).sections := by
  rw [List.mem_sections]
  induction vs with
  | nil => exact List.Forall₂.nil
  | cons u us ih =>
    change List.Forall₂ (· ∈ ·) (σ u :: List.map σ us)
      (DList D :: List.replicate us.length (DList D))
    refine List.Forall₂.cons ?_ ?_
    · exact (mem_DList D _).mpr (hσ u (List.mem_cons.mpr (Or.inl rfl)))
    · apply ih
      intro v hv
      exact hσ v (List.mem_cons.mpr (Or.inr hv))

/-- Lookup of the pointwise map recovers `σ` on members. -/
private theorem assignOfAux_map_eq (vs : List ℕ) (σ : Assign) (v : ℕ) (hv : v ∈ vs) :
    assignOfAux vs (vs.map σ) v = σ v := by
  induction vs with
  | nil => exact (List.not_mem_nil hv).elim
  | cons u us ih =>
    by_cases heq : v = u
    · subst heq
      simp [assignOfAux, List.map_cons]
    · have hvTail : v ∈ us := by
        have hmem := List.mem_cons.mp hv
        cases hmem with
        | inl h => exact absurd h heq
        | inr h => exact h
      simp only [List.map_cons, assignOfAux, heq, ite_false]
      exact ih hvTail

/-- Enumeration coverage: `σ` restricted to `D` is realized locally. -/
theorem exists_localAssigns_agree (R : SRule) (D : Finset ℕ) (σ : Assign)
    (hσ : ∀ v ∈ R.vars, σ v ∈ D) :
    ∃ a ∈ R.localAssigns D, ∀ v ∈ R.vars, a v = σ v := by
  have hσv : ∀ v ∈ R.varList, σ v ∈ D :=
    fun v hv => hσ v ((mem_varList R v).mp hv)
  refine ⟨assignOf R.varList (R.varList.map σ), ?_, ?_⟩
  · rw [mem_localAssigns]
    exact ⟨_, map_mem_sections D R.varList σ hσv, rfl⟩
  · intro v hv
    change assignOfAux R.varList (R.varList.map σ) v = σ v
    exact assignOfAux_map_eq R.varList σ v ((mem_varList R v).mpr hv)

/-- A term equal to a variable evaluates by that variable's value. -/
theorem term_eval_congr_var (t : Term) (v : ℕ) (hv : t = Term.var v)
    (σ τ : Assign) (h : σ v = τ v) : Term.eval σ t = Term.eval τ t := by
  subst hv
  simp [Term.eval, h]

/-- A member term equal to a variable gives a positive literal variable. -/
theorem lit_vars_mem_pos (r : ℕ) (ts : List Term) (t : Term) (v : ℕ)
    (hmem : t ∈ ts) (heq : t = Term.var v) : v ∈ Lit.vars (Lit.pos r ts) := by
  simp only [Lit.vars]
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨t, hmem, by simp [heq]⟩

/-- A member term equal to a variable gives a negative literal variable. -/
theorem lit_vars_mem_neg (r : ℕ) (ts : List Term) (t : Term) (v : ℕ)
    (hmem : t ∈ ts) (heq : t = Term.var v) : v ∈ Lit.vars (Lit.neg r ts) := by
  simp only [Lit.vars]
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨t, hmem, by simp [heq]⟩

/-- The left term's variable is a variable of the equality literal. -/
theorem lit_vars_mem_eq_left (s t : Term) (v : ℕ) (heq : s = Term.var v) :
    v ∈ Lit.vars (Lit.eq s t) := by
  simp only [Lit.vars]
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨s, by simp, by simp [heq]⟩

/-- The right term's variable is a variable of the equality literal. -/
theorem lit_vars_mem_eq_right (s t : Term) (v : ℕ) (heq : t = Term.var v) :
    v ∈ Lit.vars (Lit.eq s t) := by
  simp only [Lit.vars]
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨t, by simp, by simp [heq]⟩

/-- A head member term equal to a variable gives a rule variable. -/
private theorem head_vars_mem (R : SRule) (t : Term) (v : ℕ)
    (hmem : t ∈ R.head) (heq : t = Term.var v) : v ∈ R.vars := by
  simp only [SRule.vars]
  apply List.mem_append.mpr
  apply Or.inl
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨t, hmem, by simp [heq]⟩

/-- Variables of a body literal are among the rule variables. -/
theorem lit_vars_subset (R : SRule) (l : Lit) (hl : l ∈ R.body) :
    ∀ v ∈ Lit.vars l, v ∈ R.vars := by
  intro v hv
  simp only [SRule.vars]
  apply List.mem_append.mpr
  apply Or.inr
  simp only [List.mem_flatMap]
  exact ⟨l, hl, hv⟩

/-- Mapped evaluation agrees on a head term list. -/
private theorem map_head_eval_eq (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) (ts : List Term)
    (hts : ∀ t ∈ ts, ∀ v : ℕ, t = Term.var v → v ∈ R.vars) :
    ts.map (Term.eval σ) = ts.map (Term.eval τ) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    have hhead : Term.eval σ t = Term.eval τ t := by
      cases t with
      | const c => rfl
      | var v =>
        have hv : v ∈ R.vars := hts (Term.var v) (by simp) v rfl
        simp [Term.eval, h v hv]
    have htail : rest.map (Term.eval σ) = rest.map (Term.eval τ) := by
      apply ih
      intro t ht v heq
      exact hts t (List.mem_cons.mpr (Or.inr ht)) v heq
    simp [hhead, htail]

/-- Mapped evaluation agrees on a literal's relational terms. -/
private theorem map_lit_eval_eq (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) (l : Lit) (hl : l ∈ R.body)
    (ts : List Term) (hts : Lit.vars l = varsOfTerms ts) :
    ts.map (Term.eval σ) = ts.map (Term.eval τ) := by
  apply map_head_eval_eq R σ τ h ts
  intro t ht v heq
  apply lit_vars_subset R l hl v
  rw [hts]
  simp only [varsOfTerms, List.mem_flatMap]
  exact ⟨t, ht, by simp [heq]⟩

/-- Filtered positive facts agree, by induction on the body. -/
private theorem filterMap_pos_eq (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) (ls : List Lit)
    (hls : ∀ l ∈ ls, l ∈ R.body) :
    ls.filterMap (fun l => match l with
      | .pos r ts => some (r, ts.map (Term.eval σ))
      | _ => none) =
    ls.filterMap (fun l => match l with
      | .pos r ts => some (r, ts.map (Term.eval τ))
      | _ => none) := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    have hl : l ∈ R.body := hls l (by simp)
    have hrest : ∀ l ∈ rest, l ∈ R.body := by
      intro x hx
      exact hls x (List.mem_cons.mpr (Or.inr hx))
    have ih' := ih hrest
    cases l with
    | pos r ts =>
      have e : ts.map (Term.eval σ) = ts.map (Term.eval τ) := by
        apply map_lit_eval_eq R σ τ h (Lit.pos r ts) hl ts
        simp [Lit.vars]
      simp [e, ih']
    | neg r ts => simp [ih']
    | eq s t => simp [ih']

/-- Filtered negative facts agree, by induction on the body. -/
private theorem filterMap_neg_eq (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) (ls : List Lit)
    (hls : ∀ l ∈ ls, l ∈ R.body) :
    ls.filterMap (fun l => match l with
      | .neg r ts => some (r, ts.map (Term.eval σ))
      | _ => none) =
    ls.filterMap (fun l => match l with
      | .neg r ts => some (r, ts.map (Term.eval τ))
      | _ => none) := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    have hl : l ∈ R.body := hls l (by simp)
    have hrest : ∀ l ∈ rest, l ∈ R.body := by
      intro x hx
      exact hls x (List.mem_cons.mpr (Or.inr hx))
    have ih' := ih hrest
    cases l with
    | pos r ts => simp [ih']
    | neg r ts =>
      have e : ts.map (Term.eval σ) = ts.map (Term.eval τ) := by
        apply map_lit_eval_eq R σ τ h (Lit.neg r ts) hl ts
        simp [Lit.vars]
      simp [e, ih']
    | eq s t => simp [ih']

/-- Head facts agree when assignments agree on rule variables. -/
theorem SRule.headFact_congr (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) : R.headFact σ = R.headFact τ := by
  simp only [SRule.headFact]
  congr 1
  apply map_head_eval_eq R σ τ h R.head
  intro t ht v heq
  exact head_vars_mem R t v ht heq

/-- Positive facts agree when assignments agree on rule variables. -/
theorem SRule.posFacts_congr (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) : R.posFacts σ = R.posFacts τ := by
  simp only [SRule.posFacts]
  congr 1
  exact filterMap_pos_eq R σ τ h R.body (fun l hl => hl)

/-- Negative facts agree when assignments agree on rule variables. -/
theorem SRule.negFacts_congr (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) : R.negFacts σ = R.negFacts τ := by
  simp only [SRule.negFacts]
  congr 1
  exact filterMap_neg_eq R σ τ h R.body (fun l hl => hl)

/-- The equality check holds for one assignment iff for the other. -/
theorem SRule.eqHolds_congr (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) : R.eqHolds σ ↔ R.eqHolds τ := by
  have key : ∀ l ∈ R.body, Lit.eqCheck l σ = Lit.eqCheck l τ := by
    intro l hl
    cases l with
    | pos r ts => rfl
    | neg r ts => rfl
    | eq s t =>
      have hs : Term.eval σ s = Term.eval τ s := by
        cases s with
        | const c => rfl
        | var v =>
          have hv : v ∈ R.vars :=
            lit_vars_subset R (Lit.eq (Term.var v) t) hl v
              (lit_vars_mem_eq_left (Term.var v) t v rfl)
          simp [Term.eval, h v hv]
      have ht : Term.eval σ t = Term.eval τ t := by
        cases t with
        | const c => rfl
        | var v =>
          have hv : v ∈ R.vars :=
            lit_vars_subset R (Lit.eq s (Term.var v)) hl v
              (lit_vars_mem_eq_right s (Term.var v) v rfl)
          simp [Term.eval, h v hv]
      simp only [Lit.eqCheck, hs, ht]
  constructor <;> intro hh l hl
  · rw [← key l hl]
    exact hh l hl
  · rw [key l hl]
    exact hh l hl

/-- Ground rules agree when assignments agree on rule variables. -/
theorem SRule.groundAt_congr (R : SRule) (σ τ : Assign)
    (h : ∀ v ∈ R.vars, σ v = τ v) : R.groundAt σ = R.groundAt τ := by
  have hh := R.headFact_congr σ τ h
  have hp := R.posFacts_congr σ τ h
  have hn := R.negFacts_congr σ τ h
  simp only [SRule.groundAt, hh, hp, hn]

/-- Empty domain with no variables yields exactly one local assignment. -/
theorem SRule.localAssigns_empty_vars_nil (R : SRule) (h : R.vars = []) :
    (R.localAssigns ∅).length = 1 := by
  cases hV : R.varList with
  | nil =>
    simp [SRule.localAssigns, hV]
  | cons u us =>
    have hmem : u ∈ R.varList := by
      rw [hV]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hvars : u ∈ R.vars := (mem_varList R u).mp hmem
    rw [h] at hvars
    exact (List.not_mem_nil hvars).elim

/-- Empty domain with variables yields no local assignments. -/
theorem SRule.localAssigns_empty_vars_ne_nil (R : SRule) (h : R.vars ≠ []) :
    R.localAssigns ∅ = [] := by
  have hD : DList (∅ : Finset ℕ) = [] := by simp [DList]
  cases hV : R.varList with
  | nil =>
    cases hW : R.vars with
    | nil => exact absurd hW h
    | cons w ws =>
      have h1 : w ∈ R.vars := by
        rw [hW]
        exact List.mem_cons.mpr (Or.inl rfl)
      have hmem : w ∈ R.varList := (mem_varList R w).mpr h1
      rw [hV] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons u us =>
    simp only [SRule.localAssigns, hV, hD, List.length_cons]
    rw [List.replicate_succ]
    simp [List.sections]

/-- Membership in the grounded program. -/
theorem mem_ground (P : SProgram) (D : Finset ℕ)
    (g : Cslib.LogicProgramming.GroundRule Fact) :
    g ∈ P.ground D ↔ ∃ R ∈ P, ∃ σ : Assign,
      (∀ v ∈ R.vars, σ v ∈ D) ∧ R.eqHolds σ ∧ R.groundAt σ = g := by
  constructor
  · intro hg
    simp only [SProgram.ground, List.mem_toFinset, List.mem_flatMap,
      List.mem_filterMap] at hg
    obtain ⟨R, hR, a, ha, hmem⟩ := hg
    by_cases hh : R.eqHolds a
    · rw [ite_eq_left hh] at hmem
      have heq : R.groundAt a = g := Option.some_inj.mp hmem
      exact ⟨R, hR, a, mem_localAssigns_vars_mem R D a ha, hh, heq⟩
    · rw [ite_eq_right hh] at hmem
      simp at hmem
  · rintro ⟨R, hR, σ, hσ, heq, rfl⟩
    obtain ⟨a, ha, hagree⟩ := exists_localAssigns_agree R D σ hσ
    have heqA : R.eqHolds a :=
      (SRule.eqHolds_congr R a σ hagree).mpr heq
    have hgA : R.groundAt a = R.groundAt σ :=
      SRule.groundAt_congr R a σ hagree
    simp only [SProgram.ground, List.mem_toFinset, List.mem_flatMap,
      List.mem_filterMap]
    exact ⟨R, hR, a, ha, by rw [ite_eq_left heqA, hgA]⟩

/-- Negation-free rules have no negative facts. -/
theorem negFacts_eq_empty_of_negFree (R : SRule) (hR : R.NegFree) (σ : Assign) :
    R.negFacts σ = ∅ := by
  ext f
  simp only [SRule.negFacts, List.mem_toFinset, List.mem_filterMap,
    Finset.notMem_empty, iff_false]
  rintro ⟨l, hl, hmem⟩
  cases l with
  | pos r ts => simp at hmem
  | neg r ts =>
    have h := hR (Lit.neg r ts) hl
    have h2 : (Lit.neg r ts).isNeg = true := rfl
    rw [h2] at h
    exact Bool.noConfusion h
  | eq s t => simp at hmem

/-- Negation-free programs ground to definite programs. -/
theorem ground_isDefinite_of_negFree (P : SProgram) (hP : P.NegFree) (D : Finset ℕ) :
    (P.ground D).IsDefinite := by
  intro r hr
  rw [mem_ground] at hr
  obtain ⟨R, hR, σ, _, _, rfl⟩ := hr
  unfold Cslib.LogicProgramming.GroundRule.IsDefinite
  show (R.groundAt σ).neg = ∅
  exact negFacts_eq_empty_of_negFree R (hP R hR) σ

/-- Constants of a rule head/body lie in the program constants. -/
private theorem const_mem_program (P : SProgram) (R : SRule) (hR : R ∈ P)
    (c : ℕ) (hc : c ∈ R.consts) : c ∈ P.consts := by
  simp only [SProgram.consts, List.mem_flatMap]
  exact ⟨R, hR, hc⟩

/-- A head constant entry is in the domain. -/
private theorem head_const_mem (P : SProgram) (I : Finset Fact) (R : SRule)
    (hR : R ∈ P) (k : ℕ) (ht : Term.const k ∈ R.head) : k ∈ domain P I := by
  rw [mem_domain]
  apply Or.inr
  apply const_mem_program P R hR k
  simp only [SRule.consts]
  apply List.mem_append.mpr
  apply Or.inl
  exact List.mem_flatMap.mpr ⟨Term.const k, ht, by simp [Term.consts]⟩

/-- A body constant entry is in the domain. -/
private theorem body_const_mem (P : SProgram) (I : Finset Fact) (R : SRule)
    (hR : R ∈ P) (l : Lit) (hl : l ∈ R.body) (k : ℕ)
    (hk : k ∈ l.consts) : k ∈ domain P I := by
  rw [mem_domain]
  apply Or.inr
  apply const_mem_program P R hR k
  simp only [SRule.consts]
  apply List.mem_append.mpr
  apply Or.inr
  exact List.mem_flatMap.mpr ⟨l, hl, hk⟩

/-- Head entries under a domain-valued assignment lie in the domain. -/
theorem head_entries_mem (P : SProgram) (I : Finset Fact) (R : SRule) (hR : R ∈ P)
    (σ : Assign) (hσ : ∀ v ∈ R.vars, σ v ∈ domain P I)
    (c : ℕ) (hc : c ∈ (R.headFact σ).2) : c ∈ domain P I := by
  simp only [SRule.headFact] at hc
  rw [List.mem_map] at hc
  obtain ⟨t, ht, heq⟩ := hc
  cases t with
  | const k =>
    have e : k = c := heq
    exact e ▸ head_const_mem P I R hR k ht
  | var v =>
    have e : σ v = c := heq
    have hv : v ∈ R.vars := head_vars_mem R (Term.var v) v ht rfl
    exact e ▸ hσ v hv

/-- Positive and negative fact entries under a domain-valued assignment lie in the domain. -/
theorem lit_entries_mem (P : SProgram) (I : Finset Fact) (R : SRule) (hR : R ∈ P)
    (σ : Assign) (hσ : ∀ v ∈ R.vars, σ v ∈ domain P I)
    (f : Fact) (hf : f ∈ R.posFacts σ ∨ f ∈ R.negFacts σ)
    (c : ℕ) (hc : c ∈ f.2) : c ∈ domain P I := by
  cases hf with
  | inl hpos =>
    simp only [SRule.posFacts, List.mem_toFinset, List.mem_filterMap] at hpos
    obtain ⟨l, hl, hmem⟩ := hpos
    cases l with
    | pos r ts =>
      have hfEq : (r, ts.map (Term.eval σ)) = f := Option.some_inj.mp hmem
      rw [← hfEq] at hc
      simp only at hc
      rw [List.mem_map] at hc
      obtain ⟨t, ht, heq⟩ := hc
      cases t with
      | const k =>
        have e : k = c := heq
        have hk : k ∈ (Lit.pos r ts).consts :=
          List.mem_flatMap.mpr ⟨Term.const k, ht, by simp [Term.consts]⟩
        exact e ▸ body_const_mem P I R hR (Lit.pos r ts) hl k hk
      | var v =>
        have e : σ v = c := heq
        have hv : v ∈ R.vars :=
          lit_vars_subset R (Lit.pos r ts) hl v
            (lit_vars_mem_pos r ts (Term.var v) v ht rfl)
        exact e ▸ hσ v hv
    | neg r ts => simp at hmem
    | eq s t => simp at hmem
  | inr hneg =>
    simp only [SRule.negFacts, List.mem_toFinset, List.mem_filterMap] at hneg
    obtain ⟨l, hl, hmem⟩ := hneg
    cases l with
    | pos r ts => simp at hmem
    | neg r ts =>
      have hfEq : (r, ts.map (Term.eval σ)) = f := Option.some_inj.mp hmem
      rw [← hfEq] at hc
      simp only at hc
      rw [List.mem_map] at hc
      obtain ⟨t, ht, heq⟩ := hc
      cases t with
      | const k =>
        have e : k = c := heq
        have hk : k ∈ (Lit.neg r ts).consts :=
          List.mem_flatMap.mpr ⟨Term.const k, ht, by simp [Term.consts]⟩
        exact e ▸ body_const_mem P I R hR (Lit.neg r ts) hl k hk
      | var v =>
        have e : σ v = c := heq
        have hv : v ∈ R.vars :=
          lit_vars_subset R (Lit.neg r ts) hl v
            (lit_vars_mem_neg r ts (Term.var v) v ht rfl)
        exact e ▸ hσ v hv
    | eq s t => simp at hmem

end Cslib.Databases.Datalog.Negation
