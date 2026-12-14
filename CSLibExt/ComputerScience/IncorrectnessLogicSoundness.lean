/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Finite.Basic

/-!
# Soundness of incorrectness logic

Assertions are arbitrary sets of states. Validity is under-approximate reachability,
and derivability is the independent proof system of O'Hearn's incorrectness logic.

Soundness is proved by induction on derivations. Besides direct computations with the
relational semantics, the rules for constancy, local variables and substitution use three facts
about commands: a command changes only its assigned variables, which are finitely many and free
in it; changing a variable that is not free in a command commutes with running it; and renaming
the variables of a command by a permutation renames the states of its executions.
-/

@[expose] public section

namespace IncorrectnessLogic

/-- States assign a value to each variable. -/
abbrev State (Var Val : Type*) := Var → Val

/-- An assertion is an arbitrary set of states; assertions need not have finite support
or be syntactically expressible. -/
abbrev Assertion (Var Val : Type*) := Set (State Var Val)

/-- Updating one component of a state. -/
noncomputable def update {Var Val : Type*} (σ : State Var Val) (x : Var) (v : Val) :
    State Var Val := by
  classical
  exact Function.update σ x v

/-- Pure expressions with arbitrary finite-arity value operations, including constants
as operations of arity zero. -/
inductive Expr (Var Val : Type*) where
  | var (x : Var)
  | app (n : ℕ) (f : (Fin n → Val) → Val) (args : Fin n → Expr Var Val)

/-- Evaluation of a pure expression. -/
def Expr.eval {Var Val : Type*} : Expr Var Val → State Var Val → Val
  | .var x, σ => σ x
  | .app _ f args, σ => f (fun i => (args i).eval σ)

/-- The variables occurring in an expression. -/
def Expr.freeVars {Var Val : Type*} : Expr Var Val → Set Var
  | .var x => {x}
  | .app _ _ args => {x | ∃ i, x ∈ (args i).freeVars}

/-- Renaming all variables occurring in an expression. -/
def Expr.rename {Var Val : Type*} (ρ : Var → Var) : Expr Var Val → Expr Var Val
  | .var x => .var (ρ x)
  | .app n f args => .app n f (fun i => (args i).rename ρ)

/-- A pure Boolean test on a finite tuple of expressions. -/
structure Test (Var Val : Type*) where
  /-- The number of argument expressions. -/
  arity : ℕ
  /-- The argument expressions. -/
  args : Fin arity → Expr Var Val
  /-- The Boolean predicate applied to the values of the arguments. -/
  predicate : (Fin arity → Val) → Bool

/-- Evaluation of a Boolean test. -/
def Test.eval {Var Val : Type*} (B : Test Var Val) (σ : State Var Val) : Bool :=
  B.predicate (fun i => (B.args i).eval σ)

/-- The variables occurring in a test. -/
def Test.freeVars {Var Val : Type*} (B : Test Var Val) : Set Var :=
  {x | ∃ i, x ∈ (B.args i).freeVars}

/-- Renaming the variables occurring in a test. -/
def Test.rename {Var Val : Type*} (ρ : Var → Var) (B : Test Var Val) : Test Var Val :=
  { B with args := fun i => (B.args i).rename ρ }

/-- Commands of incorrectness logic: `skip`, `error`, `assume B` for a test `B`,
assignment `assign x e`, nondeterministic assignment `nondet x`, local blocks `localVar x C`,
sequencing `seq C D`, choice `choice C D` and iteration `star C`; `localVar` binds its variable
in its body. -/
inductive Command (Var Val : Type*) where
  | skip
  | error
  | assume (B : Test Var Val)
  | assign (x : Var) (e : Expr Var Val)
  | nondet (x : Var)
  | localVar (x : Var) (body : Command Var Val)
  | seq (first second : Command Var Val)
  | choice (left right : Command Var Val)
  | star (body : Command Var Val)

/-- Free command variables include assignment targets and exclude locally bound names. -/
def Command.freeVars {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error => ∅
  | .assume B => B.freeVars
  | .assign x e => {x} ∪ e.freeVars
  | .nondet x => {x}
  | .localVar x C => C.freeVars \ {x}
  | .seq C D | .choice C D => C.freeVars ∪ D.freeVars
  | .star C => C.freeVars

/-- Variables a command can modify outside its local blocks. -/
def Command.assigned {Var Val : Type*} : Command Var Val → Set Var
  | .skip | .error | .assume _ => ∅
  | .assign x _ | .nondet x => {x}
  | .localVar x C => C.assigned \ {x}
  | .seq C D | .choice C D => C.assigned ∪ D.assigned
  | .star C => C.assigned

/-- Uniform renaming, including bound names. -/
def Command.rename {Var Val : Type*} (ρ : Var → Var) : Command Var Val → Command Var Val
  | .skip => .skip
  | .error => .error
  | .assume B => .assume (B.rename ρ)
  | .assign x e => .assign (ρ x) (e.rename ρ)
  | .nondet x => .nondet (ρ x)
  | .localVar x C => .localVar (ρ x) (C.rename ρ)
  | .seq C D => .seq (C.rename ρ) (D.rename ρ)
  | .choice C D => .choice (C.rename ρ) (D.rename ρ)
  | .star C => .star (C.rename ρ)

/-- The transposition exchanging two variable names. -/
noncomputable def swap {Var : Type*} (x y : Var) : Var → Var := by
  classical
  exact (Equiv.swap x y).toFun

/-- Normal and error termination. -/
inductive Outcome where
  | ok
  | er

/-- A pair of state relations, indexed by termination outcome. -/
abbrev Semantics (Var Val : Type*) := Outcome → State Var Val → State Var Val → Prop

/-- The semantics of `skip`, also the zeroth power of a command. -/
def unitSemantics {Var Val : Type*} : Semantics Var Val :=
  fun ε σ τ => ε = .ok ∧ τ = σ

/-- Relational sequencing, with immediate errors of the first command propagated. -/
def sequence {Var Val : Type*} (R S : Semantics Var Val) : Semantics Var Val :=
  fun ε σ τ => (∃ μ, R .ok σ μ ∧ S ε μ τ) ∨ (ε = .er ∧ R .er σ τ)

/-- Finite powers: power zero is `skip`, and power `n + 1` is `C; C^n`. -/
def power {Var Val : Type*} (R : Semantics Var Val) : ℕ → Semantics Var Val
  | 0 => unitSemantics
  | n + 1 => sequence R (power R n)

/-- Normal/error relational denotation. A local block restores the same value at
both endpoints of an underlying execution; iteration is the union of finite powers. -/
noncomputable def Command.denote {Var Val : Type*} : Command Var Val → Semantics Var Val
  | .skip => unitSemantics
  | .error => fun ε σ τ => ε = .er ∧ τ = σ
  | .assume B => fun ε σ τ => ε = .ok ∧ τ = σ ∧ B.eval σ = true
  | .assign x e => fun ε σ τ => ε = .ok ∧ τ = update σ x (e.eval σ)
  | .nondet x => fun ε σ τ => ε = .ok ∧ ∃ v, τ = update σ x v
  | .localVar x C => fun ε σ τ =>
      ∃ σ₀ τ₀ v, C.denote ε σ₀ τ₀ ∧ σ = update σ₀ x v ∧ τ = update τ₀ x v
  | .seq C D => sequence C.denote D.denote
  | .choice C D => fun ε σ τ => C.denote ε σ τ ∨ D.denote ε σ τ
  | .star C => fun ε σ τ => ∃ n, power C.denote n ε σ τ

/-- Semantic freshness: changing the variable leaves assertion membership invariant.
A variable is free in an assertion exactly when this predicate fails. -/
def Fresh {Var Val : Type*} (p : Assertion Var Val) (x : Var) : Prop :=
  ∀ (σ : State Var Val) (v : Val), update σ x v ∈ p ↔ σ ∈ p

/-- Assertion substitution is the preimage under evaluation followed by state update. -/
noncomputable def substitute {Var Val : Type*} (p : Assertion Var Val) (x : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  (fun σ => update σ x (e.eval σ)) ⁻¹' p

/-- Existential assertion quantification over one state component. -/
def existsVar {Var Val : Type*} (x : Var) (p : Assertion Var Val) : Assertion Var Val :=
  {σ | ∃ v, update σ x v ∈ p}

/-- The deterministic assignment postcondition `∃ y, p[y/x] ∧ x = e[y/x]`.
Its axiom requires the old-value name `y` to be distinct from `x` and fresh in `p` and `e`. -/
noncomputable def assignmentPost {Var Val : Type*} (p : Assertion Var Val) (x y : Var)
    (e : Expr Var Val) : Assertion Var Val :=
  existsVar y (substitute p x (.var y) ∩ {σ | σ x = e.eval (update σ x (σ y))})

/-- A true incorrectness triple: every post-state has a pre-state execution witness. -/
def Valid {Var Val : Type*} (p : Assertion Var Val) (C : Command Var Val)
    (ε : Outcome) (q : Assertion Var Val) : Prop :=
  ∀ τ ∈ q, ∃ σ ∈ p, C.denote ε σ τ

/-- Derivability of incorrectness triples `[p] C [ε: q]`: the least relation closed under
the axioms and inference rules of incorrectness logic listed below (empty postcondition,
consequence, disjunction, the axioms for `skip`, `error`, `assume`, assignment and
nondeterministic assignment, both sequencing rules, both choice rules, the three iteration
rules, constancy, local variables and the two substitution rules), defined without reference
to semantic validity. -/
inductive Derivable {Var Val : Type*} :
    Assertion Var Val → Command Var Val → Outcome → Assertion Var Val → Prop where
  | empty (p : Assertion Var Val) (C : Command Var Val) (ε : Outcome) :
      Derivable p C ε ∅
  | consequence {p p' q q' : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → p ⊆ p' → q' ⊆ q → Derivable p' C ε q'
  | disjunction {p₁ p₂ q₁ q₂ : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p₁ C ε q₁ → Derivable p₂ C ε q₂ →
        Derivable (p₁ ∪ p₂) C ε (q₁ ∪ q₂)
  | skipOk (p : Assertion Var Val) : Derivable p .skip .ok p
  | skipEr (p : Assertion Var Val) : Derivable p .skip .er ∅
  | errorOk (p : Assertion Var Val) : Derivable p .error .ok ∅
  | errorEr (p : Assertion Var Val) : Derivable p .error .er p
  | assumeOk (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .ok (p ∩ {σ | B.eval σ = true})
  | assumeEr (p : Assertion Var Val) (B : Test Var Val) :
      Derivable p (.assume B) .er ∅
  | seqEr {p r : Assertion Var Val} {C D : Command Var Val} :
      Derivable p C .er r → Derivable p (.seq C D) .er r
  | seq {p q r : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C .ok q → Derivable q D ε r → Derivable p (.seq C D) ε r
  | choiceLeft {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p C ε q → Derivable p (.choice C D) ε q
  | choiceRight {p q : Assertion Var Val} {C D : Command Var Val} {ε : Outcome} :
      Derivable p D ε q → Derivable p (.choice C D) ε q
  | starZero (p : Assertion Var Val) (C : Command Var Val) :
      Derivable p (.star C) .ok p
  | starStep {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome} :
      Derivable p (.seq (.star C) C) ε q → Derivable p (.star C) ε q
  | starFamily (p : ℕ → Assertion Var Val) (C : Command Var Val) :
      (∀ n, Derivable (p n) C .ok (p (n + 1))) →
        Derivable (p 0) (.star C) .ok {σ | ∃ n, σ ∈ p n}
  | assignOk (p : Assertion Var Val) (x y : Var) (e : Expr Var Val) :
      y ≠ x → Fresh p y → y ∉ e.freeVars →
        Derivable p (.assign x e) .ok (assignmentPost p x y e)
  | assignEr (p : Assertion Var Val) (x : Var) (e : Expr Var Val) :
      Derivable p (.assign x e) .er ∅
  | nondetOk (p : Assertion Var Val) (x : Var) :
      Derivable p (.nondet x) .ok (existsVar x p)
  | nondetEr (p : Assertion Var Val) (x : Var) : Derivable p (.nondet x) .er ∅
  | constancy {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (f : Assertion Var Val) :
      Derivable p C ε q → (∀ x ∈ C.assigned, Fresh f x) →
        Derivable (p ∩ f) C ε (q ∩ f)
  | localVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Fresh p y → y ∉ C.freeVars → Derivable p (C.rename (swap x y)) ε q →
        Derivable p (.localVar x C) ε (existsVar y q)
  | substituteExpr {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x : Var) (e : Expr Var Val) :
      Derivable p C ε q → x ∉ C.freeVars →
      (∀ y ∈ e.freeVars, y ∉ C.freeVars) →
        Derivable (substitute p x e) C ε (substitute q x e)
  | substituteVar {p q : Assertion Var Val} {C : Command Var Val} {ε : Outcome}
      (x y : Var) :
      Derivable p C ε q → Fresh p y → y ∉ C.freeVars → Fresh q y →
        Derivable (substitute p x (.var y)) (C.rename (swap x y)) ε
          (substitute q x (.var y))

/-! ### Proof of soundness -/

section Soundness

variable {Var Val : Type*}

private theorem update_self' (σ : State Var Val) (x : Var) (v : Val) : update σ x v x = v := by
  classical
  exact Function.update_self x v σ

private theorem update_of_ne' (σ : State Var Val) {x y : Var} (h : y ≠ x) (v : Val) :
    update σ x v y = σ y := by
  classical
  exact Function.update_of_ne h v σ

private theorem update_idem' (σ : State Var Val) (x : Var) (v w : Val) :
    update (update σ x v) x w = update σ x w := by
  classical
  exact Function.update_idem v w σ

private theorem update_comm' (σ : State Var Val) {x y : Var} (h : x ≠ y) (v w : Val) :
    update (update σ x v) y w = update (update σ y w) x v := by
  classical
  exact Function.update_comm h v w σ

private theorem update_eq_self' (σ : State Var Val) (x : Var) : update σ x (σ x) = σ := by
  classical
  exact Function.update_eq_self x σ

private theorem update_comp_equiv' (σ : State Var Val) (e : Var ≃ Var) (x : Var) (v : Val) :
    update σ (e x) v ∘ e = update (σ ∘ e) x v := by
  classical
  change Function.update σ (e x) v ∘ e = Function.update (σ ∘ e) x v
  rw [Function.update_comp_equiv, Equiv.symm_apply_apply]

private theorem comp_equiv_inj (e : Var ≃ Var) {σ τ : State Var Val} :
    τ ∘ e = σ ∘ e ↔ τ = σ := by
  exact e.surjective.injective_comp_right.eq_iff

/-- The transposition `swap x y` as a permutation. -/
private noncomputable def swapEquiv (x y : Var) : Var ≃ Var := by
  classical
  exact Equiv.swap x y

private theorem swap_eq (x y : Var) : swap x y = ⇑(swapEquiv x y) := rfl

private theorem swapEquiv_apply_left (x y : Var) : swapEquiv x y x = y := by
  classical
  exact Equiv.swap_apply_left x y

private theorem swapEquiv_apply_right (x y : Var) : swapEquiv x y y = x := by
  classical
  exact Equiv.swap_apply_right x y

private theorem swapEquiv_apply_of_ne_of_ne {x y z : Var} (hx : z ≠ x) (hy : z ≠ y) :
    swapEquiv x y z = z := by
  classical
  exact Equiv.swap_apply_of_ne_of_ne hx hy

private theorem swapEquiv_self (x z : Var) : swapEquiv x x z = z := by
  by_cases h : z = x
  · subst h
    exact swapEquiv_apply_left z z
  · exact swapEquiv_apply_of_ne_of_ne h h

private theorem swapEquiv_swapEquiv (x y z : Var) : swapEquiv x y (swapEquiv x y z) = z := by
  classical
  exact Equiv.swap_apply_self x y z

private theorem comp_swapEquiv_self (x : Var) (σ : State Var Val) : σ ∘ swapEquiv x x = σ :=
  funext fun z => congrArg σ (swapEquiv_self x z)

/-! #### Expressions and tests -/

private theorem Expr.eval_congr {e : Expr Var Val} {σ τ : State Var Val}
    (h : ∀ y ∈ e.freeVars, σ y = τ y) : e.eval σ = e.eval τ := by
  induction e with
  | var x => exact h x rfl
  | app n f args ih =>
    simp only [Expr.eval]
    congr 1
    funext i
    exact ih i fun y hy => h y ⟨i, hy⟩

private theorem Expr.eval_update {e : Expr Var Val} {x : Var} (hx : x ∉ e.freeVars)
    (σ : State Var Val) (v : Val) : e.eval (update σ x v) = e.eval σ :=
  Expr.eval_congr fun y hy => update_of_ne' σ (fun h => hx (by rw [← h]; exact hy)) v

private theorem Expr.eval_rename (ρ : Var → Var) (e : Expr Var Val) (σ : State Var Val) :
    (e.rename ρ).eval σ = e.eval (σ ∘ ρ) := by
  induction e with
  | var x => rfl
  | app n f args ih => simp only [Expr.rename, Expr.eval, ih]

private theorem Test.eval_update {B : Test Var Val} {x : Var} (hx : x ∉ B.freeVars)
    (σ : State Var Val) (v : Val) : B.eval (update σ x v) = B.eval σ := by
  unfold Test.eval
  congr 1
  funext i
  exact Expr.eval_update (fun h => hx ⟨i, h⟩) σ v

private theorem Test.eval_rename (ρ : Var → Var) (B : Test Var Val) (σ : State Var Val) :
    (B.rename ρ).eval σ = B.eval (σ ∘ ρ) := by
  simp only [Test.eval, Test.rename, Expr.eval_rename]

/-! #### Free and assigned variables -/

private theorem assigned_subset_freeVars (C : Command Var Val) : C.assigned ⊆ C.freeVars := by
  induction C with
  | skip => exact fun _ h => h
  | error => exact fun _ h => h
  | assume _ => exact fun _ h => absurd h (fun h' => h')
  | assign x e => exact Set.subset_union_left
  | nondet x => exact fun _ h => h
  | localVar x C ih => exact Set.sdiff_subset_sdiff_left ih
  | seq C D ihC ihD => exact Set.union_subset_union ihC ihD
  | choice C D ihC ihD => exact Set.union_subset_union ihC ihD
  | star C ih => exact ih

private theorem assigned_finite (C : Command Var Val) : C.assigned.Finite := by
  induction C with
  | skip => exact Set.finite_empty
  | error => exact Set.finite_empty
  | assume _ => exact Set.finite_empty
  | assign x _ => exact Set.finite_singleton x
  | nondet x => exact Set.finite_singleton x
  | localVar x C ih => exact ih.subset Set.sdiff_subset
  | seq C D ihC ihD => exact ihC.union ihD
  | choice C D ihC ihD => exact ihC.union ihD
  | star C ih => exact ih

/-! #### Renaming -/

private theorem unit_iff (e : Var ≃ Var) (ε : Outcome) (σ τ : State Var Val) :
    unitSemantics ε σ τ ↔ unitSemantics ε (σ ∘ e) (τ ∘ e) := by
  unfold unitSemantics
  rw [comp_equiv_inj]

private theorem sequence_iff {R S R' S' : Semantics Var Val} (e : Var ≃ Var)
    (hR : ∀ ε σ τ, R ε σ τ ↔ R' ε (σ ∘ e) (τ ∘ e))
    (hS : ∀ ε σ τ, S ε σ τ ↔ S' ε (σ ∘ e) (τ ∘ e)) (ε : Outcome) (σ τ : State Var Val) :
    sequence R S ε σ τ ↔ sequence R' S' ε (σ ∘ e) (τ ∘ e) := by
  unfold sequence
  constructor
  · rintro (⟨μ, h1, h2⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨μ ∘ e, (hR _ _ _).1 h1, (hS _ _ _).1 h2⟩
    · exact Or.inr ⟨rfl, (hR _ _ _).1 h⟩
  · rintro (⟨μ, h1, h2⟩ | ⟨rfl, h⟩)
    · refine Or.inl ⟨μ ∘ e.symm, (hR _ _ _).2 ?_, (hS _ _ _).2 ?_⟩
      · simpa [Function.comp_assoc] using h1
      · simpa [Function.comp_assoc] using h2
    · exact Or.inr ⟨rfl, (hR _ _ _).2 h⟩

private theorem power_iff {R R' : Semantics Var Val} (e : Var ≃ Var)
    (hR : ∀ ε σ τ, R ε σ τ ↔ R' ε (σ ∘ e) (τ ∘ e)) (n : ℕ) :
    ∀ ε σ τ, power R n ε σ τ ↔ power R' n ε (σ ∘ e) (τ ∘ e) := by
  induction n with
  | zero => exact unit_iff e
  | succ n ih => exact sequence_iff e hR ih

private theorem denote_rename (e : Var ≃ Var) (C : Command Var Val) :
    ∀ ε σ τ, (C.rename e).denote ε σ τ ↔ C.denote ε (σ ∘ e) (τ ∘ e) := by
  induction C with
  | skip => exact unit_iff e
  | error =>
    intro ε σ τ
    change (ε = .er ∧ τ = σ) ↔ (ε = .er ∧ τ ∘ e = σ ∘ e)
    rw [comp_equiv_inj]
  | assume B =>
    intro ε σ τ
    change (ε = .ok ∧ τ = σ ∧ (B.rename e).eval σ = true) ↔
      (ε = .ok ∧ τ ∘ e = σ ∘ e ∧ B.eval (σ ∘ e) = true)
    rw [comp_equiv_inj, Test.eval_rename]
  | assign x ex =>
    intro ε σ τ
    change (ε = .ok ∧ τ = update σ (e x) ((ex.rename e).eval σ)) ↔
      (ε = .ok ∧ τ ∘ e = update (σ ∘ e) x (ex.eval (σ ∘ e)))
    rw [Expr.eval_rename, ← update_comp_equiv', comp_equiv_inj]
  | nondet x =>
    intro ε σ τ
    change (ε = .ok ∧ ∃ v, τ = update σ (e x) v) ↔ (ε = .ok ∧ ∃ v, τ ∘ e = update (σ ∘ e) x v)
    simp only [← update_comp_equiv', comp_equiv_inj]
  | localVar x C ih =>
    intro ε σ τ
    change (∃ σ₀ τ₀ v, (C.rename e).denote ε σ₀ τ₀ ∧ σ = update σ₀ (e x) v ∧
        τ = update τ₀ (e x) v) ↔
      (∃ σ₀ τ₀ v, C.denote ε σ₀ τ₀ ∧ σ ∘ e = update σ₀ x v ∧ τ ∘ e = update τ₀ x v)
    constructor
    · rintro ⟨σ₀, τ₀, v, h, rfl, rfl⟩
      exact ⟨σ₀ ∘ e, τ₀ ∘ e, v, (ih _ _ _).1 h, update_comp_equiv' _ _ _ _,
        update_comp_equiv' _ _ _ _⟩
    · rintro ⟨σ₀, τ₀, v, h, hσ, hτ⟩
      refine ⟨σ₀ ∘ e.symm, τ₀ ∘ e.symm, v, (ih _ _ _).2 ?_, ?_, ?_⟩
      · simpa [Function.comp_assoc] using h
      · rw [← comp_equiv_inj e, update_comp_equiv', hσ]
        simp [Function.comp_assoc]
      · rw [← comp_equiv_inj e, update_comp_equiv', hτ]
        simp [Function.comp_assoc]
  | seq C D ihC ihD => exact sequence_iff e ihC ihD
  | choice C D ihC ihD =>
    intro ε σ τ
    change (C.rename e).denote ε σ τ ∨ (D.rename e).denote ε σ τ ↔
      C.denote ε (σ ∘ e) (τ ∘ e) ∨ D.denote ε (σ ∘ e) (τ ∘ e)
    rw [ihC, ihD]
  | star C ih =>
    intro ε σ τ
    change (∃ n, power (C.rename e).denote n ε σ τ) ↔ ∃ n, power C.denote n ε (σ ∘ e) (τ ∘ e)
    simp only [power_iff e ih]

/-! #### Frame and non-interference -/

private theorem sequence_frame {R S : Semantics Var Val} {A : Set Var}
    (hR : ∀ ε σ τ, R ε σ τ → ∀ y ∉ A, τ y = σ y)
    (hS : ∀ ε σ τ, S ε σ τ → ∀ y ∉ A, τ y = σ y) :
    ∀ ε σ τ, sequence R S ε σ τ → ∀ y ∉ A, τ y = σ y := by
  rintro ε σ τ (⟨μ, h1, h2⟩ | ⟨-, h⟩) y hy
  · rw [hS _ _ _ h2 y hy, hR _ _ _ h1 y hy]
  · exact hR _ _ _ h y hy

private theorem power_frame {R : Semantics Var Val} {A : Set Var}
    (hR : ∀ ε σ τ, R ε σ τ → ∀ y ∉ A, τ y = σ y) (n : ℕ) :
    ∀ ε σ τ, power R n ε σ τ → ∀ y ∉ A, τ y = σ y := by
  induction n with
  | zero =>
    rintro ε σ τ ⟨-, rfl⟩ y -
    rfl
  | succ n ih => exact sequence_frame hR ih

private theorem denote_frame (C : Command Var Val) :
    ∀ ε σ τ, C.denote ε σ τ → ∀ y ∉ C.assigned, τ y = σ y := by
  induction C with
  | skip =>
    rintro ε σ τ ⟨-, rfl⟩ y -
    rfl
  | error =>
    rintro ε σ τ ⟨-, rfl⟩ y -
    rfl
  | assume B =>
    rintro ε σ τ ⟨-, rfl, -⟩ y -
    rfl
  | assign x e =>
    rintro ε σ τ ⟨-, rfl⟩ y hy
    exact update_of_ne' σ hy _
  | nondet x =>
    rintro ε σ τ ⟨-, v, rfl⟩ y hy
    exact update_of_ne' σ hy _
  | localVar x C ih =>
    rintro ε σ τ ⟨σ₀, τ₀, v, h, rfl, rfl⟩ y hy
    by_cases hyx : y = x
    · subst hyx
      rw [update_self', update_self']
    · rw [update_of_ne' _ hyx, update_of_ne' _ hyx]
      exact ih _ _ _ h y fun hm => hy ⟨hm, hyx⟩
  | seq C D ihC ihD =>
    exact sequence_frame (fun ε σ τ h y hy => ihC ε σ τ h y fun hm => hy (Or.inl hm))
      (fun ε σ τ h y hy => ihD ε σ τ h y fun hm => hy (Or.inr hm))
  | choice C D ihC ihD =>
    rintro ε σ τ (h | h) y hy
    · exact ihC _ _ _ h y fun hm => hy (Or.inl hm)
    · exact ihD _ _ _ h y fun hm => hy (Or.inr hm)
  | star C ih =>
    rintro ε σ τ ⟨n, h⟩
    exact power_frame ih n ε σ τ h

private theorem sequence_update {R S : Semantics Var Val} {x : Var} {v : Val}
    (hR : ∀ ε σ τ, R ε σ τ → R ε (update σ x v) (update τ x v))
    (hS : ∀ ε σ τ, S ε σ τ → S ε (update σ x v) (update τ x v)) :
    ∀ ε σ τ, sequence R S ε σ τ → sequence R S ε (update σ x v) (update τ x v) := by
  rintro ε σ τ (⟨μ, h1, h2⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨update μ x v, hR _ _ _ h1, hS _ _ _ h2⟩
  · exact Or.inr ⟨rfl, hR _ _ _ h⟩

private theorem power_update {R : Semantics Var Val} {x : Var} {v : Val}
    (hR : ∀ ε σ τ, R ε σ τ → R ε (update σ x v) (update τ x v)) (n : ℕ) :
    ∀ ε σ τ, power R n ε σ τ → power R n ε (update σ x v) (update τ x v) := by
  induction n with
  | zero =>
    rintro ε σ τ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ n ih => exact sequence_update hR ih

private theorem denote_update {x : Var} {v : Val} (C : Command Var Val) (hx : x ∉ C.freeVars) :
    ∀ ε σ τ, C.denote ε σ τ → C.denote ε (update σ x v) (update τ x v) := by
  induction C with
  | skip =>
    rintro ε σ τ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | error =>
    rintro ε σ τ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | assume B =>
    rintro ε σ τ ⟨rfl, rfl, hB⟩
    exact ⟨rfl, rfl, (Test.eval_update hx _ v).trans hB⟩
  | assign y e =>
    rintro ε σ τ ⟨rfl, rfl⟩
    have hxy : x ≠ y := fun h => hx (Or.inl h)
    have he : x ∉ e.freeVars := fun h => hx (Or.inr h)
    refine ⟨rfl, ?_⟩
    rw [Expr.eval_update he, update_comm' σ (Ne.symm hxy)]
  | nondet y =>
    rintro ε σ τ ⟨rfl, w, rfl⟩
    have hxy : x ≠ y := hx
    exact ⟨rfl, w, update_comm' σ (Ne.symm hxy) w v⟩
  | localVar y C ih =>
    rintro ε σ τ ⟨σ₀, τ₀, w, h, rfl, rfl⟩
    by_cases hxy : x = y
    · subst hxy
      exact ⟨σ₀, τ₀, v, h, update_idem' σ₀ x w v, update_idem' τ₀ x w v⟩
    · have hx' : x ∉ C.freeVars := fun hm => hx ⟨hm, hxy⟩
      exact ⟨update σ₀ x v, update τ₀ x v, w, ih hx' _ _ _ h,
        update_comm' σ₀ (Ne.symm hxy) w v, update_comm' τ₀ (Ne.symm hxy) w v⟩
  | seq C D ihC ihD =>
    exact sequence_update (ihC fun h => hx (Or.inl h)) (ihD fun h => hx (Or.inr h))
  | choice C D ihC ihD =>
    rintro ε σ τ (h | h)
    · exact Or.inl (ihC (fun h => hx (Or.inl h)) _ _ _ h)
    · exact Or.inr (ihD (fun h => hx (Or.inr h)) _ _ _ h)
  | star C ih =>
    rintro ε σ τ ⟨n, h⟩
    exact ⟨n, power_update (ih hx) n ε σ τ h⟩

/-! #### Fresh variables and iteration -/

private theorem mem_iff_of_eq_off {f : Assertion Var Val} {S : Set Var} (hS : S.Finite)
    (hf : ∀ x ∈ S, Fresh f x) :
    ∀ {σ τ : State Var Val}, (∀ y ∉ S, τ y = σ y) → (τ ∈ f ↔ σ ∈ f) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro σ τ h
    have : τ = σ := funext fun y => h y fun hm => hm
    rw [this]
  | @insert a s ha hs ih =>
    intro σ τ h
    have ih' : ∀ {σ τ : State Var Val}, (∀ y ∉ s, τ y = σ y) → (τ ∈ f ↔ σ ∈ f) :=
      ih fun x hx => hf x (Set.mem_insert_of_mem a hx)
    rw [← hf a (Set.mem_insert a s) τ (σ a)]
    apply ih'
    intro y hy
    by_cases hya : y = a
    · subst hya
      rw [update_self']
    · rw [update_of_ne' τ hya]
      exact h y fun hm => hm.elim hya hy

private theorem power_snoc {R : Semantics Var Val} (n : ℕ) :
    ∀ {σ μ τ ε}, power R n .ok σ μ → R ε μ τ → power R (n + 1) ε σ τ := by
  induction n with
  | zero =>
    rintro σ μ τ ε ⟨-, rfl⟩ h
    cases ε
    · exact Or.inl ⟨τ, h, rfl, rfl⟩
    · exact Or.inr ⟨rfl, h⟩
  | succ n ih =>
    rintro σ μ τ ε (⟨μ₁, h1, h2⟩ | ⟨h, -⟩) h3
    · exact Or.inl ⟨μ₁, h1, ih h2 h3⟩
    · cases h

end Soundness

/-- **Soundness of incorrectness logic.** Every triple derivable using all the axioms
and rules in `Derivable` is true for the independent normal/error relations `Command.denote`:
every state in its postcondition is reachable, with the indicated outcome, from some state
in its precondition. Assertions are arbitrary subsets of `Var → Val`; both outcomes and all
command constructs, including local blocks and finite iteration, are covered.

The fresh old-value variable in deterministic assignment is distinct from the assigned
variable. Free-variable renaming uses a transposition of names, including local binders.
Expression substitution uses the side condition that its variables and the substituted
variable are absent from the command's free variables.

P. W. O'Hearn, "Incorrectness logic", *Proceedings of the ACM on Programming Languages*
4(POPL), Article 10 (2020), Figures 2–4, Definitions 1 and 4, Lemma 3 and Theorem 5.
DOI: 10.1145/3371078. -/
theorem derivable_sound {Var Val : Type*} (p : Assertion Var Val)
    (C : Command Var Val) (ε : Outcome) (q : Assertion Var Val)
    (h : Derivable p C ε q) : Valid p C ε q := by
  induction h with
  | empty => exact fun τ hτ => hτ.elim
  | consequence _ hp hq ih =>
    intro τ hτ
    obtain ⟨σ, hσ, h⟩ := ih τ (hq hτ)
    exact ⟨σ, hp hσ, h⟩
  | disjunction _ _ ih₁ ih₂ =>
    rintro τ (hτ | hτ)
    · obtain ⟨σ, hσ, h⟩ := ih₁ τ hτ
      exact ⟨σ, Or.inl hσ, h⟩
    · obtain ⟨σ, hσ, h⟩ := ih₂ τ hτ
      exact ⟨σ, Or.inr hσ, h⟩
  | skipOk => exact fun τ hτ => ⟨τ, hτ, rfl, rfl⟩
  | skipEr => exact fun τ hτ => hτ.elim
  | errorOk => exact fun τ hτ => hτ.elim
  | errorEr => exact fun τ hτ => ⟨τ, hτ, rfl, rfl⟩
  | assumeOk => exact fun τ hτ => ⟨τ, hτ.1, rfl, rfl, hτ.2⟩
  | assumeEr => exact fun τ hτ => hτ.elim
  | seqEr _ ih =>
    intro τ hτ
    obtain ⟨σ, hσ, h⟩ := ih τ hτ
    exact ⟨σ, hσ, Or.inr ⟨rfl, h⟩⟩
  | seq _ _ ih₁ ih₂ =>
    intro τ hτ
    obtain ⟨μ, hμ, h₂⟩ := ih₂ τ hτ
    obtain ⟨σ, hσ, h₁⟩ := ih₁ μ hμ
    exact ⟨σ, hσ, Or.inl ⟨μ, h₁, h₂⟩⟩
  | choiceLeft _ ih =>
    intro τ hτ
    obtain ⟨σ, hσ, h⟩ := ih τ hτ
    exact ⟨σ, hσ, Or.inl h⟩
  | choiceRight _ ih =>
    intro τ hτ
    obtain ⟨σ, hσ, h⟩ := ih τ hτ
    exact ⟨σ, hσ, Or.inr h⟩
  | starZero => exact fun τ hτ => ⟨τ, hτ, 0, rfl, rfl⟩
  | starStep _ ih =>
    intro τ hτ
    obtain ⟨σ, hσ, (⟨μ, ⟨n, h₁⟩, h₂⟩ | ⟨rfl, n, h⟩)⟩ := ih τ hτ
    · exact ⟨σ, hσ, n + 1, power_snoc n h₁ h₂⟩
    · exact ⟨σ, hσ, n, h⟩
  | starFamily p C _ ih =>
    rintro τ ⟨n, hτ⟩
    have key : ∀ n τ, τ ∈ p n → ∃ σ ∈ p 0, ∃ m, power C.denote m .ok σ τ := by
      intro n
      induction n with
      | zero => exact fun τ hτ => ⟨τ, hτ, 0, rfl, rfl⟩
      | succ n ihn =>
        intro τ hτ
        obtain ⟨μ, hμ, h⟩ := ih n τ hτ
        obtain ⟨σ, hσ, m, hm⟩ := ihn μ hμ
        exact ⟨σ, hσ, m + 1, power_snoc m hm h⟩
    exact key n τ hτ
  | assignOk p x y e hyx hp hy =>
    rintro τ ⟨v, hτ₁, hτ₂⟩
    have hτy : update τ y v y = v := update_self' τ y v
    have hτx : update τ y v x = τ x := update_of_ne' τ (Ne.symm hyx) v
    have hcomm : update (update τ y v) x v = update (update τ x v) y v := update_comm' τ hyx v v
    change update (update τ y v) x (update τ y v y) ∈ p at hτ₁
    change update τ y v x = e.eval (update (update τ y v) x (update τ y v y)) at hτ₂
    rw [hτy, hcomm] at hτ₁
    rw [hτy, hτx, hcomm, Expr.eval_update hy] at hτ₂
    refine ⟨update τ x v, (hp (update τ x v) v).1 hτ₁, rfl, ?_⟩
    rw [← hτ₂, update_idem', update_eq_self']
  | assignEr => exact fun τ hτ => hτ.elim
  | nondetOk p x =>
    rintro τ ⟨v, hv⟩
    exact ⟨update τ x v, hv, rfl, τ x, by rw [update_idem', update_eq_self']⟩
  | nondetEr => exact fun τ hτ => hτ.elim
  | @constancy p q C ε f _ hf ih =>
    rintro τ ⟨hτ, hτf⟩
    obtain ⟨σ, hσ, h⟩ := ih τ hτ
    exact ⟨σ, ⟨hσ, (mem_iff_of_eq_off (assigned_finite C) hf (denote_frame C _ _ _ h)).1 hτf⟩, h⟩
  | @localVar p q C ε x y hp hy _ ih =>
    rintro τ ⟨v, hτ⟩
    obtain ⟨σ', hσ', h⟩ := ih _ hτ
    rw [swap_eq, denote_rename] at h
    have hyC : y ∉ C.assigned := fun hm => hy (assigned_subset_freeVars C hm)
    by_cases hxy : x = y
    · subst hxy
      rw [comp_swapEquiv_self, comp_swapEquiv_self] at h
      exact ⟨update σ' x (τ x), (hp σ' (τ x)).2 hσ', σ', update τ x v, τ x, h, rfl,
        by rw [update_idem', update_eq_self']⟩
    · have hfr := denote_frame C _ _ _ h y hyC
      simp only [Function.comp_apply, swapEquiv_apply_right, update_of_ne' τ hxy] at hfr
      have h₂ := denote_update (v := τ y) C hy _ _ _ h
      refine ⟨update σ' y (τ y), (hp σ' (τ y)).2 hσ', _, _, τ x, h₂, ?_, ?_⟩
      · funext z
        by_cases hzx : z = x
        · subst hzx
          rw [update_self', update_of_ne' _ hxy, hfr]
        · rw [update_of_ne' _ hzx]
          by_cases hzy : z = y
          · subst hzy
            rw [update_self', update_self']
          · rw [update_of_ne' _ hzy, update_of_ne' _ hzy, Function.comp_apply,
              swapEquiv_apply_of_ne_of_ne hzx hzy]
      · funext z
        by_cases hzx : z = x
        · subst hzx
          rw [update_self']
        · rw [update_of_ne' _ hzx]
          by_cases hzy : z = y
          · subst hzy
            rw [update_self']
          · rw [update_of_ne' _ hzy, Function.comp_apply, swapEquiv_apply_of_ne_of_ne hzx hzy,
              update_of_ne' _ hzy]
  | @substituteExpr p q C ε x e _ hx he ih =>
    intro τ hτ
    change update τ x (e.eval τ) ∈ q at hτ
    obtain ⟨σ', hσ', h⟩ := ih _ hτ
    have hxa : x ∉ C.assigned := fun hm => hx (assigned_subset_freeVars C hm)
    have h₂ := denote_update (v := τ x) C hx _ _ _ h
    rw [update_idem', update_eq_self'] at h₂
    refine ⟨update σ' x (τ x), ?_, h₂⟩
    change update (update σ' x (τ x)) x (e.eval (update σ' x (τ x))) ∈ p
    have hσx : σ' x = e.eval τ := by
      have := denote_frame C _ _ _ h x hxa
      rw [update_self'] at this
      exact this.symm
    have heval : e.eval (update σ' x (τ x)) = e.eval τ := Expr.eval_congr fun z hz =>
      (denote_frame C _ _ _ h₂ z fun hm => he z hz (assigned_subset_freeVars C hm)).symm
    rw [heval, update_idem', ← hσx, update_eq_self']
    exact hσ'
  | @substituteVar p q C ε x y _ hp hy _ ih =>
    intro τ hτ
    change update τ x (τ y) ∈ q at hτ
    obtain ⟨σ', hσ', h⟩ := ih _ hτ
    by_cases hxy : x = y
    · subst hxy
      rw [update_eq_self'] at h
      refine ⟨σ', ?_, ?_⟩
      · change update σ' x (σ' x) ∈ p
        rw [update_eq_self']
        exact hσ'
      · rw [swap_eq, denote_rename, comp_swapEquiv_self, comp_swapEquiv_self]
        exact h
    · have h₂ := denote_update (v := τ x) C hy _ _ _ h
      have hτs : update (update τ x (τ y)) y (τ x) = τ ∘ swapEquiv x y := by
        funext z
        by_cases hzx : z = x
        · subst hzx
          rw [update_of_ne' _ hxy, update_self', Function.comp_apply, swapEquiv_apply_left]
        · by_cases hzy : z = y
          · subst hzy
            rw [update_self', Function.comp_apply, swapEquiv_apply_right]
          · rw [update_of_ne' _ hzy, update_of_ne' _ hzx, Function.comp_apply,
              swapEquiv_apply_of_ne_of_ne hzx hzy]
      refine ⟨update σ' y (τ x) ∘ swapEquiv x y, ?_, ?_⟩
      · change update (update σ' y (τ x) ∘ swapEquiv x y) x
          ((update σ' y (τ x) ∘ swapEquiv x y) y) ∈ p
        have hg : update (update σ' y (τ x) ∘ swapEquiv x y) x
            ((update σ' y (τ x) ∘ swapEquiv x y) y) = update σ' y (σ' x) := by
          funext z
          by_cases hzx : z = x
          · subst hzx
            rw [update_self', update_of_ne' _ hxy, Function.comp_apply, swapEquiv_apply_right,
              update_of_ne' _ hxy]
          · rw [update_of_ne' _ hzx]
            by_cases hzy : z = y
            · subst hzy
              rw [update_self', Function.comp_apply, swapEquiv_apply_right, update_of_ne' _ hxy]
            · rw [update_of_ne' _ hzy, Function.comp_apply, swapEquiv_apply_of_ne_of_ne hzx hzy,
                update_of_ne' _ hzy]
        rw [hg]
        exact (hp σ' (σ' x)).2 hσ'
      · rw [swap_eq, denote_rename]
        have hss : (update σ' y (τ x) ∘ swapEquiv x y) ∘ swapEquiv x y = update σ' y (τ x) :=
          funext fun z => congrArg (update σ' y (τ x)) (swapEquiv_swapEquiv x y z)
        rw [hss, ← hτs]
        exact h₂

end IncorrectnessLogic
