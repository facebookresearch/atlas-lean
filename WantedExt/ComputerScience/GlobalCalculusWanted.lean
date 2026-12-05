/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted

/-!
# The global calculus of choreographies

The global calculus (GC) of Carbone, Grohmann, Hildebrandt and López,
*A Logic for Choreographies* (PLACES 2010): choreography syntax
(Definition 2.1), structural congruence (§2.1) and the labelled
transition semantics (Table 1, §2.2).

The wanted construction `globalCalculus` packages structural congruence
(`GlobalCalculus.Cong`) and the labelled transition relation
(`GlobalCalculus.Step`) over the choreography syntax `Chor`,
characterized by the congruence laws and the semantic rules. Both
relations are pinned down exactly: the source defines each as the
*minimum* relation satisfying its laws/rules, stated here as the
induction principles `congr_induct` and `step_induct`. In particular
there is no silent step: a conditional moves only through a labelled
transition of the chosen branch (`step_ifT`, `step_ifF`).

Encoding notes. Session channels bound by initiation and process
variables bound by recursion use de Bruijn indices (`SessRef`,
`PVarRef`), so α-equivalent terms are identical and α-conversion is
`congr_refl`. Configurations range over well-scoped choreographies
(`WellScoped` at `0 0`): every session and process index is bound by an
enclosing binder, while free named references (`SessRef.free`,
`PVarRef.free`) stay available. Branch families carry distinct labels
(`List.Nodup` on the mapped label list), so each selection label has at
most one continuation. Expression evaluation is partial (`Option Val`):
a communication or conditional whose guard does not evaluate to a value
is stuck, as in the source judgment `σ(e@A)⇓v`. Initiation picks a
session channel fresh for its subterm (`step_init`), parallel lifting
checks freshness against the sibling choreography (`step_par`), and the
signature supplies a fresh channel for every finite used set
(`ChorSig.freshEx`). Session types (§2.3) are not part of this page.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Choreography

universe u

/-- Signature of the global calculus: the sorts of participants, shared
(service) channels, session channels, variables, process variables,
branching labels, values and expressions, with partial evaluation of an
expression at a participant in that participant's part of the store
(`none` when the expression does not evaluate, as in the source
judgment `σ(e@A)⇓v`), two distinct boolean values, and a fresh session
channel for every finite used set. -/
structure ChorSig where
  P : Type u
  Svc : Type u
  Sess : Type u
  Var : Type u
  PVar : Type u
  Lbl : Type u
  Val : Type u
  Expr : Type u
  eval : Expr → P → (Var → Val) → Option Val
  tt : Val
  ff : Val
  tt_ne_ff : tt ≠ ff
  freshEx : ∀ (used : List Sess), ∃ h, h ∉ used

/-- A session-channel occurrence: a free channel or a de Bruijn index
bound by an enclosing session initiation. -/
inductive SessRef (S : ChorSig.{u}) where
  | free : S.Sess → SessRef S
  | bvar : Nat → SessRef S

/-- A process-variable occurrence: a free variable or a de Bruijn index
bound by an enclosing recursion binder. -/
inductive PVarRef (S : ChorSig.{u}) where
  | free : S.PVar → PVarRef S
  | bvar : Nat → PVarRef S

/-- Choreographies (Definition 2.1): inaction, session initiation,
in-session communication, labelled choice, parallel composition,
conditional, process variables and recursion. `init` binds session
index `0` in its continuation; `mu` binds process-variable index `0` in
its body; the receiving variable of `com` does not bind. -/
inductive Chor (S : ChorSig.{u}) where
  | nil : Chor S
  | init : S.P → S.P → S.Svc → Chor S → Chor S
  | com : S.P → S.P → SessRef S → S.Expr → S.Var → Chor S → Chor S
  | bra : S.P → S.P → SessRef S → List (S.Lbl × Chor S) → Chor S
  | par : Chor S → Chor S → Chor S
  | ite : S.Expr → S.P → Chor S → Chor S → Chor S
  | pvar : PVarRef S → Chor S
  | mu : Chor S → Chor S

/-- Lift a session-channel occurrence. -/
def liftSessRef (S : ChorSig.{u}) (cutoff : Nat) : SessRef S → SessRef S
  | .free h => .free h
  | .bvar i => if cutoff ≤ i then .bvar (i + 1) else .bvar i

mutual
/-- Lift free session indices at or above `cutoff` (entering an
initiation). -/
def liftSess (S : ChorSig.{u}) (cutoff : Nat) : Chor S → Chor S
  | .nil => .nil
  | .init A B a C => .init A B a (liftSess S (cutoff + 1) C)
  | .com A B k e y C =>
      .com A B (liftSessRef S cutoff k) e y (liftSess S cutoff C)
  | .bra A B k br =>
      .bra A B (liftSessRef S cutoff k) (liftSessBranches S cutoff br)
  | .par C₁ C₂ => .par (liftSess S cutoff C₁) (liftSess S cutoff C₂)
  | .ite e A C₁ C₂ => .ite e A (liftSess S cutoff C₁) (liftSess S cutoff C₂)
  | .pvar X => .pvar X
  | .mu C => .mu (liftSess S cutoff C)

/-- Lift over a branch list. -/
def liftSessBranches (S : ChorSig.{u}) (cutoff : Nat) :
    List (S.Lbl × Chor S) → List (S.Lbl × Chor S)
  | [] => []
  | (l, C) :: br => (l, liftSess S cutoff C) :: liftSessBranches S cutoff br
end

/-- Substitute in a session-channel occurrence. -/
def substSessRef (S : ChorSig.{u}) (h : S.Sess) (cutoff : Nat) :
    SessRef S → SessRef S
  | .free h' => .free h'
  | .bvar i =>
      if i = cutoff then .free h
      else if cutoff < i then .bvar (i - 1) else .bvar i

mutual
/-- Substitute free channel `h` for session index `cutoff`. -/
def substSess (S : ChorSig.{u}) (h : S.Sess) (cutoff : Nat) :
    Chor S → Chor S
  | .nil => .nil
  | .init A B a C => .init A B a (substSess S h (cutoff + 1) C)
  | .com A B k e y C =>
      .com A B (substSessRef S h cutoff k) e y (substSess S h cutoff C)
  | .bra A B k br =>
      .bra A B (substSessRef S h cutoff k) (substSessBranches S h cutoff br)
  | .par C₁ C₂ => .par (substSess S h cutoff C₁) (substSess S h cutoff C₂)
  | .ite e A C₁ C₂ =>
      .ite e A (substSess S h cutoff C₁) (substSess S h cutoff C₂)
  | .pvar X => .pvar X
  | .mu C => .mu (substSess S h cutoff C)

/-- Substitute over a branch list. -/
def substSessBranches (S : ChorSig.{u}) (h : S.Sess) (cutoff : Nat) :
    List (S.Lbl × Chor S) → List (S.Lbl × Chor S)
  | [] => []
  | (l, C) :: br =>
      (l, substSess S h cutoff C) :: substSessBranches S h cutoff br
end

/-- Lift a process-variable occurrence. -/
def liftPVarRef (S : ChorSig.{u}) (cutoff : Nat) : PVarRef S → PVarRef S
  | .free X => .free X
  | .bvar i => if cutoff ≤ i then .bvar (i + 1) else .bvar i

mutual
/-- Lift free process-variable indices at or above `cutoff` (entering a
recursion binder). -/
def liftPVar (S : ChorSig.{u}) (cutoff : Nat) : Chor S → Chor S
  | .nil => .nil
  | .init A B a C => .init A B a (liftPVar S cutoff C)
  | .com A B k e y C => .com A B k e y (liftPVar S cutoff C)
  | .bra A B k br => .bra A B k (liftPVarBranches S cutoff br)
  | .par C₁ C₂ => .par (liftPVar S cutoff C₁) (liftPVar S cutoff C₂)
  | .ite e A C₁ C₂ => .ite e A (liftPVar S cutoff C₁) (liftPVar S cutoff C₂)
  | .pvar X => .pvar (liftPVarRef S cutoff X)
  | .mu C => .mu (liftPVar S (cutoff + 1) C)

/-- Lift over a branch list. -/
def liftPVarBranches (S : ChorSig.{u}) (cutoff : Nat) :
    List (S.Lbl × Chor S) → List (S.Lbl × Chor S)
  | [] => []
  | (l, C) :: br => (l, liftPVar S cutoff C) :: liftPVarBranches S cutoff br
end

mutual
/-- Substitute choreography `D` for process-variable index `cutoff`. -/
def substPVar (S : ChorSig.{u}) (D : Chor S) (cutoff : Nat) :
    Chor S → Chor S
  | .nil => .nil
  | .init A B a C => .init A B a (substPVar S (liftSess S 0 D) cutoff C)
  | .com A B k e y C => .com A B k e y (substPVar S D cutoff C)
  | .bra A B k br => .bra A B k (substPVarBranches S D cutoff br)
  | .par C₁ C₂ => .par (substPVar S D cutoff C₁) (substPVar S D cutoff C₂)
  | .ite e A C₁ C₂ =>
      .ite e A (substPVar S D cutoff C₁) (substPVar S D cutoff C₂)
  | .pvar (.free X) => .pvar (.free X)
  | .pvar (.bvar i) =>
      if i = cutoff then D
      else if cutoff < i then .pvar (.bvar (i - 1)) else .pvar (.bvar i)
  | .mu C => .mu (substPVar S (liftPVar S 0 D) (cutoff + 1) C)

/-- Substitute over a branch list. -/
def substPVarBranches (S : ChorSig.{u}) (D : Chor S) (cutoff : Nat) :
    List (S.Lbl × Chor S) → List (S.Lbl × Chor S)
  | [] => []
  | (l, C) :: br =>
      (l, substPVar S D cutoff C) :: substPVarBranches S D cutoff br
end

/-- Free session channels of a choreography. -/
inductive SessFree (S : ChorSig.{u}) : Chor S → S.Sess → Prop where
  | init_cont {A B : S.P} {a : S.Svc} {C : Chor S} {h : S.Sess} :
      SessFree S C h → SessFree S (.init A B a C) h
  | com_subj {A B : S.P} {e : S.Expr} {y : S.Var} {C : Chor S}
      {h : S.Sess} :
      SessFree S (.com A B (.free h) e y C) h
  | com_cont {A B : S.P} {k : SessRef S} {e : S.Expr} {y : S.Var}
      {C : Chor S} {h : S.Sess} :
      SessFree S C h → SessFree S (.com A B k e y C) h
  | bra_subj {A B : S.P} {br : List (S.Lbl × Chor S)} {h : S.Sess} :
      SessFree S (.bra A B (.free h) br) h
  | bra_mem {A B : S.P} {k : SessRef S} {br : List (S.Lbl × Chor S)}
      {l : S.Lbl} {Cc : Chor S} {h : S.Sess} :
      (l, Cc) ∈ br → SessFree S Cc h → SessFree S (.bra A B k br) h
  | par_left {C₁ C₂ : Chor S} {h : S.Sess} :
      SessFree S C₁ h → SessFree S (.par C₁ C₂) h
  | par_right {C₁ C₂ : Chor S} {h : S.Sess} :
      SessFree S C₂ h → SessFree S (.par C₁ C₂) h
  | ite_left {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S} {h : S.Sess} :
      SessFree S C₁ h → SessFree S (.ite e A C₁ C₂) h
  | ite_right {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S} {h : S.Sess} :
      SessFree S C₂ h → SessFree S (.ite e A C₁ C₂) h
  | mu_cont {C : Chor S} {h : S.Sess} :
      SessFree S C h → SessFree S (.mu C) h

/-- A session-channel occurrence scoped under `m` session binders: free
channels are always scoped, bound indices must be below `m`. -/
inductive SessRefScoped (S : ChorSig.{u}) : Nat → SessRef S → Prop where
  | free (m : Nat) (h : S.Sess) : SessRefScoped S m (.free h)
  | bvar (m : Nat) (i : Nat) (h : i < m) : SessRefScoped S m (.bvar i)

/-- A process-variable occurrence scoped under `n` recursion binders. -/
inductive PVarRefScoped (S : ChorSig.{u}) : Nat → PVarRef S → Prop where
  | free (n : Nat) (X : S.PVar) : PVarRefScoped S n (.free X)
  | bvar (n : Nat) (i : Nat) (h : i < n) : PVarRefScoped S n (.bvar i)

/-- Well-scoped choreographies under `m` session and `n` process
binders: every session and process index is bound by an enclosing
binder, free named references stay available, and every branch list has
distinct labels, so each selection label has at most one continuation. -/
inductive WellScoped (S : ChorSig.{u}) : Nat → Nat → Chor S → Prop where
  | nil (m n : Nat) : WellScoped S m n .nil
  | init {m n : Nat} {A B : S.P} {a : S.Svc} {C : Chor S} :
      WellScoped S (m + 1) n C → WellScoped S m n (.init A B a C)
  | com {m n : Nat} {A B : S.P} {k : SessRef S} {e : S.Expr} {y : S.Var}
      {C : Chor S} :
      SessRefScoped S m k → WellScoped S m n C →
      WellScoped S m n (.com A B k e y C)
  | bra {m n : Nat} {A B : S.P} {k : SessRef S}
      {br : List (S.Lbl × Chor S)} :
      SessRefScoped S m k →
      (∀ l : S.Lbl, ∀ Cc : Chor S, (l, Cc) ∈ br → WellScoped S m n Cc) →
      (br.map Prod.fst).Nodup → WellScoped S m n (.bra A B k br)
  | par {m n : Nat} {C₁ C₂ : Chor S} :
      WellScoped S m n C₁ → WellScoped S m n C₂ →
      WellScoped S m n (.par C₁ C₂)
  | ite {m n : Nat} {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S} :
      WellScoped S m n C₁ → WellScoped S m n C₂ →
      WellScoped S m n (.ite e A C₁ C₂)
  | pvar {m n : Nat} {X : PVarRef S} :
      PVarRefScoped S n X → WellScoped S m n (.pvar X)
  | mu {m n : Nat} {C : Chor S} :
      WellScoped S m (n + 1) C → WellScoped S m n (.mu C)

/-- Transition labels: session initiation, in-session communication and
branch selection. -/
inductive Label (S : ChorSig.{u}) where
  | init : S.P → S.P → S.Svc → S.Sess → Label S
  | com : S.P → S.P → S.Sess → Label S
  | sel : S.P → S.P → S.Sess → S.Lbl → Label S

/-- States map located variables `x@A` to values. -/
def State (S : ChorSig.{u}) := S.Var × S.P → S.Val

/-- Configurations pair a state with a well-scoped choreography: every
session and process index is bound, while free named channels and
process variables stay available, and every branch list has distinct
labels. -/
def Config (S : ChorSig.{u}) := State S × { C : Chor S // WellScoped S 0 0 C }

/-- The global calculus: structural congruence and the labelled
transition relation, characterized by the laws of §2.1 and the rules of
Table 1. Each relation is the minimum one satisfying its laws/rules,
stated as the induction principles `congr_induct` and `step_induct`. -/
structure GlobalCalculus (S : ChorSig.{u}) where
  /-- Structural congruence. -/
  Cong : Chor S → Chor S → Prop
  /-- Labelled transitions on configurations. -/
  Step : Config S → Label S → Config S → Prop
  /-- Congruence is reflexive. -/
  congr_refl : ∀ C : Chor S, Cong C C
  /-- Congruence is symmetric. -/
  congr_symm : ∀ {C C' : Chor S}, Cong C C' → Cong C' C
  /-- Congruence is transitive. -/
  congr_trans : ∀ {C C' C'' : Chor S},
    Cong C C' → Cong C' C'' → Cong C C''
  /-- Parallel composition is commutative. -/
  par_comm : ∀ C₁ C₂ : Chor S, Cong (.par C₁ C₂) (.par C₂ C₁)
  /-- Parallel composition is associative. -/
  par_assoc : ∀ C₁ C₂ C₃ : Chor S,
    Cong (.par (.par C₁ C₂) C₃) (.par C₁ (.par C₂ C₃))
  /-- Inaction is the unit of parallel composition. -/
  par_nil : ∀ C : Chor S, Cong (.par C .nil) C
  /-- Recursion unfolds: `μX.C ≡ C[μX.C/X]`. -/
  mu_unfold : ∀ C : Chor S, Cong (.mu C) (substPVar S (.mu C) 0 C)
  /-- Congruence under initiation. -/
  congr_init : ∀ {A B : S.P} {a : S.Svc} {C C' : Chor S},
    Cong C C' → Cong (.init A B a C) (.init A B a C')
  /-- Congruence under communication. -/
  congr_com : ∀ {A B : S.P} {k : SessRef S} {e : S.Expr} {y : S.Var}
    {C C' : Chor S}, Cong C C' → Cong (.com A B k e y C) (.com A B k e y C')
  /-- Congruence under choice, covering both branch lists, which have
  distinct labels. -/
  congr_bra : ∀ {A B : S.P} {k : SessRef S}
    {br br' : List (S.Lbl × Chor S)},
    (br.map Prod.fst).Nodup → (br'.map Prod.fst).Nodup →
    (∀ l : S.Lbl, ∀ Cc : Chor S, (l, Cc) ∈ br →
      ∃ Cc' : Chor S, (l, Cc') ∈ br' ∧ Cong Cc Cc') →
    (∀ l : S.Lbl, ∀ Cc' : Chor S, (l, Cc') ∈ br' →
      ∃ Cc : Chor S, (l, Cc) ∈ br ∧ Cong Cc Cc') →
    Cong (.bra A B k br) (.bra A B k br')
  /-- Congruence under the left of a parallel composition. -/
  congr_par_left : ∀ {C₁ C₁' C₂ : Chor S},
    Cong C₁ C₁' → Cong (.par C₁ C₂) (.par C₁' C₂)
  /-- Congruence under the right of a parallel composition. -/
  congr_par_right : ∀ {C₁ C₂ C₂' : Chor S},
    Cong C₂ C₂' → Cong (.par C₁ C₂) (.par C₁ C₂')
  /-- Congruence under both branches of a conditional. -/
  congr_ite : ∀ {e : S.Expr} {A : S.P} {C₁ C₁' C₂ C₂' : Chor S},
    Cong C₁ C₁' → Cong C₂ C₂' →
    Cong (.ite e A C₁ C₂) (.ite e A C₁' C₂')
  /-- Congruence under recursion. -/
  congr_mu : ∀ {C C' : Chor S}, Cong C C' → Cong (.mu C) (.mu C')
  /-- Congruence is the minimum relation satisfying the laws above. -/
  congr_induct : ∀ (P : Chor S → Chor S → Prop),
    (∀ C : Chor S, P C C) →
    (∀ {C C' : Chor S}, Cong C C' → P C C' → P C' C) →
    (∀ {C C' C'' : Chor S}, Cong C C' → Cong C' C'' →
      P C C' → P C' C'' → P C C'') →
    (∀ C₁ C₂ : Chor S, P (.par C₁ C₂) (.par C₂ C₁)) →
    (∀ C₁ C₂ C₃ : Chor S,
      P (.par (.par C₁ C₂) C₃) (.par C₁ (.par C₂ C₃))) →
    (∀ C : Chor S, P (.par C .nil) C) →
    (∀ C : Chor S, P (.mu C) (substPVar S (.mu C) 0 C)) →
    (∀ {A B : S.P} {a : S.Svc} {C C' : Chor S},
      Cong C C' → P C C' → P (.init A B a C) (.init A B a C')) →
    (∀ {A B : S.P} {k : SessRef S} {e : S.Expr} {y : S.Var}
      {C C' : Chor S}, Cong C C' → P C C' →
      P (.com A B k e y C) (.com A B k e y C')) →
    (∀ {A B : S.P} {k : SessRef S} {br br' : List (S.Lbl × Chor S)},
      (br.map Prod.fst).Nodup → (br'.map Prod.fst).Nodup →
      (∀ l : S.Lbl, ∀ Cc : Chor S, (l, Cc) ∈ br →
        ∃ Cc' : Chor S, (l, Cc') ∈ br' ∧ Cong Cc Cc') →
      (∀ l : S.Lbl, ∀ Cc' : Chor S, (l, Cc') ∈ br' →
        ∃ Cc : Chor S, (l, Cc) ∈ br ∧ Cong Cc Cc') →
      (∀ l : S.Lbl, ∀ Cc : Chor S, (l, Cc) ∈ br → ∀ Cc' : Chor S,
        (l, Cc') ∈ br' → Cong Cc Cc' → P Cc Cc') →
      (∀ l : S.Lbl, ∀ Cc' : Chor S, (l, Cc') ∈ br' → ∀ Cc : Chor S,
        (l, Cc) ∈ br → Cong Cc Cc' → P Cc Cc') →
      P (.bra A B k br) (.bra A B k br')) →
    (∀ {C₁ C₁' C₂ : Chor S},
      Cong C₁ C₁' → P C₁ C₁' → P (.par C₁ C₂) (.par C₁' C₂)) →
    (∀ {C₁ C₂ C₂' : Chor S},
      Cong C₂ C₂' → P C₂ C₂' → P (.par C₁ C₂) (.par C₁ C₂')) →
    (∀ {e : S.Expr} {A : S.P} {C₁ C₁' C₂ C₂' : Chor S},
      Cong C₁ C₁' → P C₁ C₁' → Cong C₂ C₂' → P C₂ C₂' →
      P (.ite e A C₁ C₂) (.ite e A C₁' C₂')) →
    (∀ {C C' : Chor S}, Cong C C' → P C C' → P (.mu C) (.mu C')) →
    ∀ {C C' : Chor S}, Cong C C' → P C C'
  /-- G-Init: initiation with a fresh session channel. -/
  step_init : ∀ {σ : State S} {A B : S.P} {a : S.Svc} {C : Chor S}
    {h : S.Sess} {hc_src : WellScoped S 0 0 (.init A B a C)}
    {hc_tgt : WellScoped S 0 0 (substSess S h 0 C)},
    ¬ SessFree S (.init A B a C) h →
    Step (σ, ⟨.init A B a C, hc_src⟩) (.init A B a h)
      (σ, ⟨substSess S h 0 C, hc_tgt⟩)
  /-- G-Com: the value of `e` at `A` is stored into `y` at `B`; the
  expression must evaluate. -/
  step_com : ∀ {σ σ' : State S} {A B : S.P} {k : S.Sess} {e : S.Expr}
    {y : S.Var} {C : Chor S} {v : S.Val}
    {hc_src : WellScoped S 0 0 (.com A B (.free k) e y C)}
    {hc_tgt : WellScoped S 0 0 C},
    S.eval e A (fun x => σ (x, A)) = some v →
    σ' (y, B) = v → (∀ x : S.Var × S.P, x ≠ (y, B) → σ' x = σ x) →
    Step (σ, ⟨.com A B (.free k) e y C, hc_src⟩) (.com A B k)
      (σ', ⟨C, hc_tgt⟩)
  /-- G-Choice: branch selection. -/
  step_bra : ∀ {σ : State S} {A B : S.P} {k : S.Sess}
    {br : List (S.Lbl × Chor S)} {l : S.Lbl} {Cc : Chor S}
    {hc_src : WellScoped S 0 0 (.bra A B (.free k) br)}
    {hc_tgt : WellScoped S 0 0 Cc},
    (l, Cc) ∈ br →
    Step (σ, ⟨.bra A B (.free k) br, hc_src⟩) (.sel A B k l)
      (σ, ⟨Cc, hc_tgt⟩)
  /-- G-IfT: the guard holds and the first branch moves. -/
  step_ifT : ∀ {σ σ' : State S} {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S}
    {ℓ : Label S} {C₁' : Chor S}
    {hc_src : WellScoped S 0 0 (.ite e A C₁ C₂)}
    {hc_left : WellScoped S 0 0 C₁} {hc_left' : WellScoped S 0 0 C₁'},
    S.eval e A (fun x => σ (x, A)) = some S.tt →
    Step (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
    Step (σ, ⟨.ite e A C₁ C₂, hc_src⟩) ℓ (σ', ⟨C₁', hc_left'⟩)
  /-- G-IfF: the guard fails and the second branch moves. -/
  step_ifF : ∀ {σ σ' : State S} {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S}
    {ℓ : Label S} {C₂' : Chor S}
    {hc_src : WellScoped S 0 0 (.ite e A C₁ C₂)}
    {hc_right : WellScoped S 0 0 C₂} {hc_right' : WellScoped S 0 0 C₂'},
    S.eval e A (fun x => σ (x, A)) = some S.ff →
    Step (σ, ⟨C₂, hc_right⟩) ℓ (σ', ⟨C₂', hc_right'⟩) →
    Step (σ, ⟨.ite e A C₁ C₂, hc_src⟩) ℓ (σ', ⟨C₂', hc_right'⟩)
  /-- G-Par: interleaving on the left, with the fresh session of an
  initiation fresh for the sibling choreography. -/
  step_par : ∀ {σ σ' : State S} {C₁ C₂ : Chor S} {ℓ : Label S}
    {C₁' : Chor S} {hc_src : WellScoped S 0 0 (.par C₁ C₂)}
    {hc_left : WellScoped S 0 0 C₁}
    {hc_left' : WellScoped S 0 0 C₁'}
    {hc_tgt : WellScoped S 0 0 (.par C₁' C₂)},
    Step (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
    (∀ A B : S.P, ∀ a : S.Svc, ∀ h : S.Sess,
      ℓ = .init A B a h → ¬ SessFree S C₂ h) →
    Step (σ, ⟨.par C₁ C₂, hc_src⟩) ℓ (σ', ⟨.par C₁' C₂, hc_tgt⟩)
  /-- G-Struct: transitions are closed under congruence. -/
  step_struct : ∀ {σ σ' : State S} {C C' C'' C''' : Chor S}
    {ℓ : Label S} {hc : WellScoped S 0 0 C} {hc' : WellScoped S 0 0 C'}
    {hc'' : WellScoped S 0 0 C''} {hc''' : WellScoped S 0 0 C'''},
    Cong C C' → Step (σ, ⟨C', hc'⟩) ℓ (σ', ⟨C'', hc''⟩) →
    Cong C'' C''' → Step (σ, ⟨C, hc⟩) ℓ (σ', ⟨C''', hc'''⟩)
  /-- Transitions form the minimum relation satisfying the rules above. -/
  step_induct : ∀ (P : Config S → Label S → Config S → Prop),
    (∀ {σ : State S} {A B : S.P} {a : S.Svc} {C : Chor S} {h : S.Sess}
      {hc_src : WellScoped S 0 0 (.init A B a C)}
      {hc_tgt : WellScoped S 0 0 (substSess S h 0 C)},
      ¬ SessFree S (.init A B a C) h →
      P (σ, ⟨.init A B a C, hc_src⟩) (.init A B a h)
        (σ, ⟨substSess S h 0 C, hc_tgt⟩)) →
    (∀ {σ σ' : State S} {A B : S.P} {k : S.Sess} {e : S.Expr} {y : S.Var}
      {C : Chor S} {v : S.Val}
      {hc_src : WellScoped S 0 0 (.com A B (.free k) e y C)}
      {hc_tgt : WellScoped S 0 0 C},
      S.eval e A (fun x => σ (x, A)) = some v →
      σ' (y, B) = v → (∀ x : S.Var × S.P, x ≠ (y, B) → σ' x = σ x) →
      P (σ, ⟨.com A B (.free k) e y C, hc_src⟩) (.com A B k)
        (σ', ⟨C, hc_tgt⟩)) →
    (∀ {σ : State S} {A B : S.P} {k : S.Sess}
      {br : List (S.Lbl × Chor S)} {l : S.Lbl} {Cc : Chor S}
      {hc_src : WellScoped S 0 0 (.bra A B (.free k) br)}
      {hc_tgt : WellScoped S 0 0 Cc},
      (l, Cc) ∈ br →
      P (σ, ⟨.bra A B (.free k) br, hc_src⟩) (.sel A B k l)
        (σ, ⟨Cc, hc_tgt⟩)) →
    (∀ {σ σ' : State S} {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S}
      {ℓ : Label S} {C₁' : Chor S}
      {hc_src : WellScoped S 0 0 (.ite e A C₁ C₂)}
      {hc_left : WellScoped S 0 0 C₁} {hc_left' : WellScoped S 0 0 C₁'},
      S.eval e A (fun x => σ (x, A)) = some S.tt →
      Step (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
      P (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
      P (σ, ⟨.ite e A C₁ C₂, hc_src⟩) ℓ (σ', ⟨C₁', hc_left'⟩)) →
    (∀ {σ σ' : State S} {e : S.Expr} {A : S.P} {C₁ C₂ : Chor S}
      {ℓ : Label S} {C₂' : Chor S}
      {hc_src : WellScoped S 0 0 (.ite e A C₁ C₂)}
      {hc_right : WellScoped S 0 0 C₂} {hc_right' : WellScoped S 0 0 C₂'},
      S.eval e A (fun x => σ (x, A)) = some S.ff →
      Step (σ, ⟨C₂, hc_right⟩) ℓ (σ', ⟨C₂', hc_right'⟩) →
      P (σ, ⟨C₂, hc_right⟩) ℓ (σ', ⟨C₂', hc_right'⟩) →
      P (σ, ⟨.ite e A C₁ C₂, hc_src⟩) ℓ (σ', ⟨C₂', hc_right'⟩)) →
    (∀ {σ σ' : State S} {C₁ C₂ : Chor S} {ℓ : Label S} {C₁' : Chor S}
      {hc_src : WellScoped S 0 0 (.par C₁ C₂)}
      {hc_left : WellScoped S 0 0 C₁}
      {hc_left' : WellScoped S 0 0 C₁'}
      {hc_tgt : WellScoped S 0 0 (.par C₁' C₂)},
      Step (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
      P (σ, ⟨C₁, hc_left⟩) ℓ (σ', ⟨C₁', hc_left'⟩) →
      (∀ A B : S.P, ∀ a : S.Svc, ∀ h : S.Sess,
        ℓ = .init A B a h → ¬ SessFree S C₂ h) →
      P (σ, ⟨.par C₁ C₂, hc_src⟩) ℓ (σ', ⟨.par C₁' C₂, hc_tgt⟩)) →
    (∀ {σ σ' : State S} {C C' C'' C''' : Chor S} {ℓ : Label S}
      {hc : WellScoped S 0 0 C} {hc' : WellScoped S 0 0 C'}
      {hc'' : WellScoped S 0 0 C''} {hc''' : WellScoped S 0 0 C'''},
      Cong C C' → Step (σ, ⟨C', hc'⟩) ℓ (σ', ⟨C'', hc''⟩) →
      P (σ, ⟨C', hc'⟩) ℓ (σ', ⟨C'', hc''⟩) → Cong C'' C''' →
      P (σ, ⟨C, hc⟩) ℓ (σ', ⟨C''', hc'''⟩)) →
    ∀ {cfg cfg' : Config S} {ℓ : Label S}, Step cfg ℓ cfg' → P cfg ℓ cfg'

/-- **The global calculus of choreographies.** Structural congruence
(`GlobalCalculus.Cong`) and the labelled transition relation
(`GlobalCalculus.Step`) on configurations over the choreography syntax
`Chor`: `Cong` is the least congruence making parallel composition a
commutative monoid with unit `nil` and unfolding recursion, and `Step`
is the least relation satisfying the initiation, communication, choice,
conditional, parallel and congruence-closure rules of Table 1 (Carbone,
Grohmann, Hildebrandt and López, *A Logic for Choreographies*,
PLACES 2010, Definition 2.1 and §§2.1–2.2,
https://doi.org/10.4204/EPTCS.69.3). Configurations range over
well-scoped choreographies (`WellScoped` at `0 0`) with distinct branch
labels; evaluation is partial (`Option Val`), and initiation is fresh
for its subterm and, through parallel lifting, for its sibling
(`ChorSig.freshEx` supplies fresh channels). -/
public def_wanted globalCalculus (S : ChorSig.{u}) : GlobalCalculus S

end Cslib.Choreography
