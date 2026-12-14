/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax
public import CSLibExt.Computability.Languages.ContextFree.Probabilistic

/-!
# A frozen seven-rule compositional fragment

Three tokens (everybody, admires, someone), six categories, and seven
distinct rules. The valid-domain compiler assigns each valid tree its
simply typed lambda term through seven typed semantic actions, and
the valid sentence trees are exactly the two designated parses.
-/

@[expose] public section

namespace Cslib.Language.CompositionalFragment

open Cslib.Languages.LambdaCalculus.Stlc
open scoped CslibStlc

/-- **Tokens of the compositional fragment.**
The fragment has three tokens, numbered $0, 1, 2$: everybody ($0$), admires ($1$) and someone ($2$).
-/
abbrev Token := Fin 3

/-- **Categories of the compositional fragment.**
The fragment has six categories, numbered $0$ to $5$: S ($0$, the start category), Subj ($1$), Obj
($2$), TV ($3$), VP ($4$) and SP ($5$). -/
abbrev Cat := Fin 6

/-- **The token "everybody".**
In the seven-rule compositional grammar fragment, the token "everybody" is the token with index 0.
-/
def everybodyTok : Token := 0

/-- **The token "admires".**
In the seven-rule compositional grammar fragment, the token "admires" is the token with index 1. -/
def admiresTok : Token := 1

/-- **The token "someone".**
In the seven-rule compositional grammar fragment, the token "someone" is the token with index 2. -/
def someoneTok : Token := 2

/-- **The sentence category.**
In the seven-rule compositional grammar fragment, the sentence category S, the start category, is
the category with index 0. -/
def catS : Cat := 0

/-- **The category of subjects.**
In the seven-rule compositional grammar fragment, the subject category Subj is the category with
index 1. -/
def catSubj : Cat := 1

/-- **The category of objects.**
In the seven-rule compositional grammar fragment, the object category Obj is the category with index
2. -/
def catObj : Cat := 2

/-- **The category TV.**
The category TV of the fragment is category number $3$ of six. -/
def catTV : Cat := 3

/-- **The category VP.**
The category VP of the fragment is category number $4$ of six. -/
def catVP : Cat := 4

/-- **The category SP.**
The category SP of the fragment is category number $5$ of six. -/
def catSP : Cat := 5

/-- **The type of entities.**
In the seven-rule fragment, the semantic type $e$ of entities is one of the two base types of the
simple type system over two base types (the other being the type $t$ of truth values). -/
def eTy : Ty Bool := Ty.base false

/-- **The type of truth values.**
In the seven-rule fragment, the semantic type $t$ of truth values is the second of the two base
types of the simple type system over two base types (the other being the type $e$ of entities). -/
def tTy : Ty Bool := Ty.base true

/-- **The type of predicates.**
In the seven-rule fragment, the semantic type $P$ of predicates is the function type $e \Rightarrow
t$ from entities to truth values. -/
def PTy : Ty Bool := eTy ⇒ tTy

/-- **The type of generalized quantifiers.**
In the seven-rule fragment, the semantic type $Q$ of generalized quantifiers is $(e \Rightarrow t)
\Rightarrow t$, from predicates to truth values. -/
def QTy : Ty Bool := PTy ⇒ tTy

/-- **The type of transitive-verb relations.**
In the seven-rule fragment, the semantic type $R$ of transitive-verb relations is $e \Rightarrow e
\Rightarrow t$. -/
def RTy : Ty Bool := eTy ⇒ eTy ⇒ tTy

/-- **The lexical context.**
The lexical context of the seven-rule fragment lists three typed variables in order: position 0 is
"everybody" of the quantifier type $Q$, position 1 is "someone" of type $Q$, and position 2 is
"admires" of the relation type $R$, with positions counted from the head of the list. -/
def LexCtx : List (Ty Bool) := [QTy, QTy, RTy]

/-- **Semantic types of the categories.**
Each category of the fragment gets a simple type over the base types $e$ (entities) and $t$ (truth
values): S has type $t$; Subj and Obj have type $(e \to t) \to t$; TV has type $e \to e \to t$; VP
and SP have type $e \to t$. -/
def catTy (c : Cat) : Ty Bool :=
  match c.val with
  | 0 => tTy
  | 1 => QTy
  | 2 => QTy
  | 3 => RTy
  | 4 => PTy
  | _ => PTy

theorem catTy_S : catTy catS = tTy := rfl
theorem catTy_Subj : catTy catSubj = QTy := rfl
theorem catTy_Obj : catTy catObj = QTy := rfl
theorem catTy_TV : catTy catTV = RTy := rfl
theorem catTy_VP : catTy catVP = PTy := rfl
theorem catTy_SP : catTy catSP = PTy := rfl

/-- **The seven rules of the compositional fragment.**
The fragment's rules, numbered $0$ to $6$, are $S \to \mathrm{Subj}\ \mathrm{VP}$,
$\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$, $S \to \mathrm{SP}\ \mathrm{Obj}$,
$\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$ everybody, $\mathrm{Obj} \to$
someone and $\mathrm{TV} \to$ admires. Rules $0$ to $3$ are binary and rules $4$ to $6$ are
terminal. -/
def ruleOf (i : Fin 7) : ContextFreeRule Token Cat :=
  match i.val with
  | 0 => ⟨catS, [Symbol.nonterminal catSubj, Symbol.nonterminal catVP]⟩
  | 1 => ⟨catVP, [Symbol.nonterminal catTV, Symbol.nonterminal catObj]⟩
  | 2 => ⟨catS, [Symbol.nonterminal catSP, Symbol.nonterminal catObj]⟩
  | 3 => ⟨catSP, [Symbol.nonterminal catSubj, Symbol.nonterminal catTV]⟩
  | 4 => ⟨catSubj, [Symbol.terminal everybodyTok]⟩
  | 5 => ⟨catObj, [Symbol.terminal someoneTok]⟩
  | _ => ⟨catTV, [Symbol.terminal admiresTok]⟩

/-- **Grammar of the compositional fragment.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. The
grammar has the six categories S, Subj, Obj, TV, VP and SP as nonterminals, start symbol S, and
exactly these seven rules. -/
def g : ContextFreeGrammar Token where
  NT := Cat
  initial := catS
  rules := ({ruleOf 0, ruleOf 1, ruleOf 2, ruleOf 3, ruleOf 4, ruleOf 5,
    ruleOf 6} : Finset (ContextFreeRule Token Cat))

/-- Decidable equality on the grammar's nonterminals (as for `ambG.NT`
in Probabilistic.lean). -/
instance : DecidableEq g.NT := inferInstanceAs (DecidableEq Cat)

theorem ruleOf_zero : ruleOf 0 =
    ⟨catS, [Symbol.nonterminal catSubj, Symbol.nonterminal catVP]⟩ := rfl

theorem ruleOf_one : ruleOf 1 =
    ⟨catVP, [Symbol.nonterminal catTV, Symbol.nonterminal catObj]⟩ := rfl

theorem ruleOf_two : ruleOf 2 =
    ⟨catS, [Symbol.nonterminal catSP, Symbol.nonterminal catObj]⟩ := rfl

theorem ruleOf_three : ruleOf 3 =
    ⟨catSP, [Symbol.nonterminal catSubj, Symbol.nonterminal catTV]⟩ := rfl

theorem ruleOf_four : ruleOf 4 =
    ⟨catSubj, [Symbol.terminal everybodyTok]⟩ := rfl

theorem ruleOf_five : ruleOf 5 =
    ⟨catObj, [Symbol.terminal someoneTok]⟩ := rfl

theorem ruleOf_six : ruleOf 6 =
    ⟨catTV, [Symbol.terminal admiresTok]⟩ := rfl

/-- **The seven rules of the fragment are distinct.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. The
numbering of the rules is injective: distinct numbers give distinct rules. -/
theorem ruleOf_injective : Function.Injective ruleOf := by decide

/-- **The fragment grammar has exactly the seven rules.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. The rule
set of the fragment's grammar is exactly the set of the seven rules numbered $0$ to $6$. -/
theorem g_rules : g.rules =
    {ruleOf 0, ruleOf 1, ruleOf 2, ruleOf 3, ruleOf 4, ruleOf 5,
      ruleOf 6} := rfl

/-- **The compositional fragment grammar has seven rules.**
The context-free grammar of the compositional fragment, with start symbol $S$ and rules $S \to
\text{Subj}\ \text{VP}$, $\text{VP} \to \text{TV}\ \text{Obj}$, $S \to \text{SP}\ \text{Obj}$,
$\text{SP} \to \text{Subj}\ \text{TV}$, $\text{Subj} \to \textit{everybody}$, $\text{Obj} \to
\textit{someone}$, $\text{TV} \to \textit{admires}$, has exactly seven distinct rules. -/
theorem g_rules_card : g.rules.card = 7 := by decide

theorem mem_rules_iff (r : ContextFreeRule Token Cat) :
    r ∈ g.rules ↔ r = ruleOf 0 ∨ r = ruleOf 1 ∨ r = ruleOf 2 ∨ r = ruleOf 3 ∨
      r = ruleOf 4 ∨ r = ruleOf 5 ∨ r = ruleOf 6 := by
  show r ∈ ({ruleOf 0, ruleOf 1, ruleOf 2, ruleOf 3, ruleOf 4, ruleOf 5,
    ruleOf 6} : Finset (ContextFreeRule Token Cat)) ↔
      r = ruleOf 0 ∨ r = ruleOf 1 ∨ r = ruleOf 2 ∨ r = ruleOf 3 ∨
        r = ruleOf 4 ∨ r = ruleOf 5 ∨ r = ruleOf 6
  simp [Finset.mem_insert, Finset.mem_singleton]

theorem valid_leaf_cases (A : Cat) (a : Token)
    (h : IsValidTree Token g (.leaf A a)) :
    (A = catSubj ∧ a = everybodyTok) ∨ (A = catObj ∧ a = someoneTok) ∨
      (A = catTV ∧ a = admiresTok) := by
  simp only [IsValidTree] at h
  have hmem : (⟨A, [Symbol.terminal a]⟩ : ContextFreeRule Token Cat) ∈ g.rules := h
  rw [mem_rules_iff] at hmem
  rcases hmem with h|h|h|h|h|h|h
  · rw [ruleOf_zero] at h; simp at h
  · rw [ruleOf_one] at h; simp at h
  · rw [ruleOf_two] at h; simp at h
  · rw [ruleOf_three] at h; simp at h
  · rw [ruleOf_four] at h; simp at h; exact Or.inl h
  · rw [ruleOf_five] at h; simp at h; exact Or.inr (Or.inl h)
  · rw [ruleOf_six] at h; simp at h; exact Or.inr (Or.inr h)

theorem valid_node_cases (A B C : Cat)
    (h : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
      ContextFreeRule Token Cat) ∈ g.rules) :
    (A = catS ∧ B = catSubj ∧ C = catVP) ∨
      (A = catVP ∧ B = catTV ∧ C = catObj) ∨
      (A = catS ∧ B = catSP ∧ C = catObj) ∨
      (A = catSP ∧ B = catSubj ∧ C = catTV) := by
  rw [mem_rules_iff] at h
  rcases h with h|h|h|h|h|h|h
  · rw [ruleOf_zero] at h; simp at h; exact Or.inl h
  · rw [ruleOf_one] at h; simp at h; exact Or.inr (Or.inl h)
  · rw [ruleOf_two] at h; simp at h; exact Or.inr (Or.inr (Or.inl h))
  · rw [ruleOf_three] at h; simp at h; exact Or.inr (Or.inr (Or.inr h))
  · rw [ruleOf_four] at h; simp at h
  · rw [ruleOf_five] at h; simp at h
  · rw [ruleOf_six] at h; simp at h

/-! ### The seven typed semantic actions -/

/-- **Semantic action of the rule S → Subj VP.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. For terms $q : Q$ and $v : P$ in any context, the action of
$S \to \mathrm{Subj}\ \mathrm{VP}$ is the application $q\, v : t$. -/
def actS1 {Γ : List (Ty Bool)} (qs : Tm Γ QTy) (vp : Tm Γ PTy) :
    Tm Γ tTy :=
  Tm.app qs vp

/-- **Semantic action of the rule VP → TV Obj.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. For terms $\rho : R$ and $q : Q$ in any context, the action of
$\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$ is $\lambda x.\, q\, (\lambda y.\, \rho\, x\, y) : P$,
with $\rho$ and $q$ weakened under the new binders. -/
def actVP {Γ : List (Ty Bool)} (r : Tm Γ RTy) (qo : Tm Γ QTy) :
    Tm Γ PTy :=
  Tm.lam (Tm.app (Tm.weaken qo)
    (Tm.lam (Tm.app (Tm.app (Tm.weaken (Tm.weaken r))
      (Tm.var (Var.succ Var.zero))) (Tm.var Var.zero))))

/-- **Semantic action of the rule S → SP Obj.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. For terms $s : P$ and $q : Q$ in any context, the action of
$S \to \mathrm{SP}\ \mathrm{Obj}$ is the application $q\, s : t$: the object's quantifier takes
scope over the predicate. -/
def actSObj {Γ : List (Ty Bool)} (sp : Tm Γ PTy) (qo : Tm Γ QTy) :
    Tm Γ tTy :=
  Tm.app qo sp

/-- **Semantic action of the rule SP → Subj TV.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. For terms $q : Q$ and $\rho : R$ in any context, the action of
$\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$ is $\lambda y.\, q\, (\lambda x.\, \rho\, x\, y) : P$,
with $q$ and $\rho$ weakened under the new binders. -/
def actSP {Γ : List (Ty Bool)} (qs : Tm Γ QTy) (r : Tm Γ RTy) :
    Tm Γ PTy :=
  Tm.lam (Tm.app (Tm.weaken qs)
    (Tm.lam (Tm.app (Tm.app (Tm.weaken (Tm.weaken r))
      (Tm.var Var.zero)) (Tm.var (Var.succ Var.zero)))))

/-- **Lexical term of everybody.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. The lexical term of everybody is the variable in slot $0$ of the
context $[Q, Q, R]$; it has type $Q$. -/
def everybodyTm : Tm LexCtx QTy := Tm.var Var.zero

/-- **Lexical term of someone.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. The lexical term of someone is the variable in slot $1$ of the
context $[Q, Q, R]$; it has type $Q$, the same type as the term of everybody, but it is a different
variable. -/
def someoneTm : Tm LexCtx QTy := Tm.var (Var.succ Var.zero)

/-- **Lexical term of admires.**
Over the base types $e$ (entities) and $t$ (truth values), write $P = e \to t$,
$Q = (e \to t) \to t$ and $R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types
$t$, $Q$, $Q$, $R$, $P$ and $P$. The lexical term of admires is the variable in slot $2$ of the
context $[Q, Q, R]$; it has type $R$. -/
def admiresTm : Tm LexCtx RTy := Tm.var (Var.succ (Var.succ Var.zero))

/-! ### The valid-domain compiler -/

/-- **Compiling a derivation tree to its meaning.**
Every valid derivation tree of the seven-rule fragment is compiled, by structural recursion on the
tree, to a simply typed term in the lexical context whose type is the semantic type of the tree's
root category, using exactly the seven semantic actions of the fragment: the three lexical leaves
("everybody" as a subject, "someone" as an object, "admires" as a transitive verb) and the four
combination rules. An invalid tree has no validity proof, so no term is assigned to it, and the
result does not depend on which validity proof is used. -/
def compile : (tr : PDerivTree Cat Token) → IsValidTree Token g tr →
    Tm LexCtx (catTy tr.rootOf)
  | .leaf A a, h => by
      refine if h1 : A = catSubj ∧ a = everybodyTok then ?_ else ?_
      · obtain ⟨rfl, rfl⟩ := h1
        exact everybodyTm
      · refine if h2 : A = catObj ∧ a = someoneTok then ?_ else ?_
        · obtain ⟨rfl, rfl⟩ := h2
          exact someoneTm
        · refine if h3 : A = catTV ∧ a = admiresTok then ?_ else ?_
          · obtain ⟨rfl, rfl⟩ := h3
            exact admiresTm
          · have hc := valid_leaf_cases A a h
            have hfalse : False := by
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
              · exact h3 ⟨rfl, rfl⟩
            exact False.elim hfalse
  | .node A B C l r, h => by
      have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
          ContextFreeRule Token Cat) ∈ g.rules ∧
          l.rootOf = B ∧ r.rootOf = C ∧
          IsValidTree Token g l ∧ IsValidTree Token g r := h
      obtain ⟨hrule, hBl, hCr, hVl, hVr⟩ := h'
      have cl := compile l hVl
      have cr := compile r hVr
      refine if h1 : A = catS ∧ B = catSubj ∧ C = catVP then ?_ else ?_
      · obtain ⟨rfl, rfl, rfl⟩ := h1
        have e1 : Tm LexCtx (catTy catSubj) := hBl ▸ cl
        have e2 : Tm LexCtx (catTy catVP) := hCr ▸ cr
        exact actS1 e1 e2
      · refine if h2 : A = catVP ∧ B = catTV ∧ C = catObj then ?_ else ?_
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have e1 : Tm LexCtx (catTy catTV) := hBl ▸ cl
          have e2 : Tm LexCtx (catTy catObj) := hCr ▸ cr
          exact actVP e1 e2
        · refine if h3 : A = catS ∧ B = catSP ∧ C = catObj then ?_ else ?_
          · obtain ⟨rfl, rfl, rfl⟩ := h3
            have e1 : Tm LexCtx (catTy catSP) := hBl ▸ cl
            have e2 : Tm LexCtx (catTy catObj) := hCr ▸ cr
            exact actSObj e1 e2
          · refine if h4 : A = catSP ∧ B = catSubj ∧ C = catTV then ?_ else ?_
            · obtain ⟨rfl, rfl, rfl⟩ := h4
              have e1 : Tm LexCtx (catTy catSubj) := hBl ▸ cl
              have e2 : Tm LexCtx (catTy catTV) := hCr ▸ cr
              exact actSP e1 e2
            · have hc := valid_node_cases A B C hrule
              have hfalse : False := by
                rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact h1 ⟨rfl, rfl, rfl⟩
                · exact h2 ⟨rfl, rfl, rfl⟩
                · exact h3 ⟨rfl, rfl, rfl⟩
                · exact h4 ⟨rfl, rfl, rfl⟩
              exact False.elim hfalse

/-- **Compiling a tree with a known root.**
For a category $B$ and a valid derivation tree of the seven-rule fragment whose root is $B$, the
compiled meaning at $B$ is the term of $B$'s semantic type, in the lexical context, obtained by
compiling the tree; the equality of the root with $B$ identifies the type of the compiled term with
$B$'s semantic type. -/
def compileAt (B : Cat) (tr : PDerivTree Cat Token) (hroot : tr.rootOf = B)
    (h : IsValidTree Token g tr) : Tm LexCtx (catTy B) :=
  hroot ▸ compile tr h

/-- **Compiled term is independent of the validity proof.**
For a derivation tree that is valid for the grammar, the compiled lambda term is the same for any
two proofs of its validity. -/
theorem compile_proof_irrel (tr : PDerivTree Cat Token)
    (h₁ h₂ : IsValidTree Token g tr) : compile tr h₁ = compile tr h₂ := by
  rfl

/-- **Compiling a node of the rule S → Subj VP.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Let $l$ and $r$ be valid derivation trees
rooted at Subj and VP whose combination by the rule $S \to \mathrm{Subj}\ \mathrm{VP}$ is valid, and
let $q$ and $v$ be the compiled terms of $l$ and $r$. Then compiling the combined tree gives
$q\, v$, the rule's semantic action applied to the compiled children. -/
theorem compile_node_s_subject_wide (l r : PDerivTree Cat Token)
    (hVl : IsValidTree Token g l) (hVr : IsValidTree Token g r)
    (hl : l.rootOf = catSubj) (hr : r.rootOf = catVP)
    (h : IsValidTree Token g (PDerivTree.node catS catSubj catVP l r)) :
    compile (PDerivTree.node catS catSubj catVP l r) h =
      actS1 (compileAt catSubj l hl hVl) (compileAt catVP r hr hVr) := by
  have hdec : (⟨catS, [Symbol.nonterminal catSubj, Symbol.nonterminal catVP]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules := by decide
  have hcanon : h = ⟨hdec, hl, hr, hVl, hVr⟩ := rfl
  rw [hcanon]
  rfl

/-- **Compiling a node of the rule VP → TV Obj.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Let $l$ and $r$ be valid derivation trees
rooted at TV and Obj whose combination by the rule $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$ is
valid, and let $\rho$ and $q$ be the compiled terms of $l$ and $r$. Then compiling the combined tree
gives $\lambda x.\, q\, (\lambda y.\, \rho\, x\, y)$, the rule's semantic action applied to the
compiled children. -/
theorem compile_node_vp_apply_object (l r : PDerivTree Cat Token)
    (hVl : IsValidTree Token g l) (hVr : IsValidTree Token g r)
    (hl : l.rootOf = catTV) (hr : r.rootOf = catObj)
    (h : IsValidTree Token g (PDerivTree.node catVP catTV catObj l r)) :
    compile (PDerivTree.node catVP catTV catObj l r) h =
      actVP (compileAt catTV l hl hVl) (compileAt catObj r hr hVr) := by
  have hdec : (⟨catVP, [Symbol.nonterminal catTV, Symbol.nonterminal catObj]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules := by decide
  have hcanon : h = ⟨hdec, hl, hr, hVl, hVr⟩ := rfl
  rw [hcanon]
  rfl

/-- **Compiling a node of the rule S → SP Obj.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Let $l$ and $r$ be valid derivation trees
rooted at SP and Obj whose combination by the rule $S \to \mathrm{SP}\ \mathrm{Obj}$ is valid, and
let $s$ and $q$ be the compiled terms of $l$ and $r$. Then compiling the combined tree gives
$q\, s$, the rule's semantic action applied to the compiled children. -/
theorem compile_node_s_object_wide (l r : PDerivTree Cat Token)
    (hVl : IsValidTree Token g l) (hVr : IsValidTree Token g r)
    (hl : l.rootOf = catSP) (hr : r.rootOf = catObj)
    (h : IsValidTree Token g (PDerivTree.node catS catSP catObj l r)) :
    compile (PDerivTree.node catS catSP catObj l r) h =
      actSObj (compileAt catSP l hl hVl) (compileAt catObj r hr hVr) := by
  have hdec : (⟨catS, [Symbol.nonterminal catSP, Symbol.nonterminal catObj]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules := by decide
  have hcanon : h = ⟨hdec, hl, hr, hVl, hVr⟩ := rfl
  rw [hcanon]
  rfl

/-- **Compiling a node of the rule SP → Subj TV.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Let $l$ and $r$ be valid derivation trees
rooted at Subj and TV whose combination by the rule $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$ is
valid, and let $q$ and $\rho$ be the compiled terms of $l$ and $r$. Then compiling the combined tree
gives $\lambda y.\, q\, (\lambda x.\, \rho\, x\, y)$, the rule's semantic action applied to the
compiled children. -/
theorem compile_node_sp_apply_subject (l r : PDerivTree Cat Token)
    (hVl : IsValidTree Token g l) (hVr : IsValidTree Token g r)
    (hl : l.rootOf = catSubj) (hr : r.rootOf = catTV)
    (h : IsValidTree Token g (PDerivTree.node catSP catSubj catTV l r)) :
    compile (PDerivTree.node catSP catSubj catTV l r) h =
      actSP (compileAt catSubj l hl hVl) (compileAt catTV r hr hVr) := by
  have hdec : (⟨catSP, [Symbol.nonterminal catSubj, Symbol.nonterminal catTV]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules := by decide
  have hcanon : h = ⟨hdec, hl, hr, hVl, hVr⟩ := rfl
  rw [hcanon]
  rfl

/-- **Compiling the leaf Subj → everybody.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Compiling the valid leaf
${\mathrm{Subj}} \to$ everybody gives the lexical term of everybody, the variable in slot $0$. -/
theorem compile_leaf_everybody
    (h : IsValidTree Token g (PDerivTree.leaf catSubj everybodyTok)) :
    compile (PDerivTree.leaf catSubj everybodyTok) h = everybodyTm := by
  have hdec : IsValidTree Token g (PDerivTree.leaf catSubj everybodyTok) := by
    show (⟨catSubj, [Symbol.terminal everybodyTok]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules
    decide
  have hcanon : h = hdec := rfl
  rw [hcanon]
  rfl

/-- **Compiling the leaf Obj → someone.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Compiling the valid leaf
${\mathrm{Obj}} \to$ someone gives the lexical term of someone, the variable in slot $1$. -/
theorem compile_leaf_someone
    (h : IsValidTree Token g (PDerivTree.leaf catObj someoneTok)) :
    compile (PDerivTree.leaf catObj someoneTok) h = someoneTm := by
  have hdec : IsValidTree Token g (PDerivTree.leaf catObj someoneTok) := by
    show (⟨catObj, [Symbol.terminal someoneTok]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules
    decide
  have hcanon : h = hdec := rfl
  rw [hcanon]
  rfl

/-- **Compiling the leaf TV → admires.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. Over the
base types $e$ (entities) and $t$ (truth values), write $P = e \to t$, $Q = (e \to t) \to t$ and
$R = e \to e \to t$; the categories S, Subj, Obj, TV, VP and SP have types $t$, $Q$, $Q$, $R$, $P$
and $P$. Lexical terms live in the context $[Q, Q, R]$, whose variables in slots $0$, $1$ and $2$
stand for everybody, someone and admires. The compiler sends each valid derivation tree to a simply
typed term of its root category's type in that context. Compiling the valid leaf ${\mathrm{TV}} \to$
admires gives the lexical term of admires, the variable in slot $2$. -/
theorem compile_leaf_admires
    (h : IsValidTree Token g (PDerivTree.leaf catTV admiresTok)) :
    compile (PDerivTree.leaf catTV admiresTok) h = admiresTm := by
  have hdec : IsValidTree Token g (PDerivTree.leaf catTV admiresTok) := by
    show (⟨catTV, [Symbol.terminal admiresTok]⟩ :
      ContextFreeRule Token g.NT) ∈ g.rules
    decide
  have hcanon : h = hdec := rfl
  rw [hcanon]
  rfl

/-! ### The two designated parses and the exact classification -/

/-- **The surface-scope parse.**
The surface parse of "everybody admires someone" in the seven-rule fragment is the derivation tree
that combines the transitive verb "admires" with the object "someone" into a verb phrase VP, and
then combines the subject "everybody" with that verb phrase into a sentence S. Its meaning is
$\mathrm{everybody}(\lambda x.\ \mathrm{someone}(\lambda y.\ \mathrm{admires}\ x\ y))$. -/
def surfaceTree : PDerivTree Cat Token :=
  PDerivTree.node catS catSubj catVP
    (PDerivTree.leaf catSubj everybodyTok)
    (PDerivTree.node catVP catTV catObj
      (PDerivTree.leaf catTV admiresTok)
      (PDerivTree.leaf catObj someoneTok))
/-- **The inverse-scope parse.**
The inverse parse of "everybody admires someone" in the seven-rule fragment is the derivation tree
that combines the subject "everybody" with the transitive verb "admires" into a sentence missing its
object (SP), and then combines that with the object "someone" into a sentence S. Its meaning is
$\mathrm{someone}(\lambda y.\ \mathrm{everybody}(\lambda x.\ \mathrm{admires}\ x\ y))$. This
bracketing is a deliberately artificial scope alternative, not a claim about English syntax. -/
def inverseTree : PDerivTree Cat Token :=
  PDerivTree.node catS catSP catObj
    (PDerivTree.node catSP catSubj catTV
      (PDerivTree.leaf catSubj everybodyTok)
      (PDerivTree.leaf catTV admiresTok))
    (PDerivTree.leaf catObj someoneTok)

/-- **The sentence of the compositional fragment.**
The fragment's sentence is the token list everybody admires someone. -/
def word : List Token := [everybodyTok, admiresTok, someoneTok]

theorem surfaceTree_valid : IsValidTree Token g surfaceTree := by
  simp only [surfaceTree, IsValidTree, PDerivTree.rootOf]
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;> decide
theorem inverseTree_valid : IsValidTree Token g inverseTree := by
  simp only [inverseTree, IsValidTree, PDerivTree.rootOf]
  refine ⟨?_, rfl, rfl, ⟨?_, rfl, rfl, ?_, ?_⟩, ?_⟩ <;> decide

theorem surfaceTree_root : surfaceTree.rootOf = catS := rfl
theorem inverseTree_root : inverseTree.rootOf = catS := rfl

theorem surfaceTree_yield : surfaceTree.yieldOf = word := rfl
theorem inverseTree_yield : inverseTree.yieldOf = word := rfl

theorem surfaceTree_depth : surfaceTree.depthOf = 3 := rfl
theorem inverseTree_depth : inverseTree.depthOf = 3 := rfl

/-- **The two parses are distinct.**
The surface parse and the inverse parse of the token string "everybody admires someone" in the
seven-rule fragment are different derivation trees. -/
theorem surface_ne_inverse : surfaceTree ≠ inverseTree := by decide

theorem valid_root_subj (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catSubj →
    tr = PDerivTree.leaf catSubj everybodyTok := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, _hBl, _hCr, _hVl, _hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)

theorem valid_root_obj (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catObj →
    tr = PDerivTree.leaf catObj someoneTok := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hroot (by decide)
    · rfl
    · exact absurd hroot (by decide)
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, _hBl, _hCr, _hVl, _hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)

theorem valid_root_tv (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catTV →
    tr = PDerivTree.leaf catTV admiresTok := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
    · rfl
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, _hBl, _hCr, _hVl, _hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)

theorem valid_root_vp (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catVP →
    tr = PDerivTree.node catVP catTV catObj
      (PDerivTree.leaf catTV admiresTok)
      (PDerivTree.leaf catObj someoneTok) := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, hBl, hCr, hVl, hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · have hl := valid_root_tv l hVl hBl
      have hr := valid_root_obj r hVr hCr
      rw [hl, hr]
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)

theorem valid_root_sp (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catSP →
    tr = PDerivTree.node catSP catSubj catTV
      (PDerivTree.leaf catSubj everybodyTok)
      (PDerivTree.leaf catTV admiresTok) := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, hBl, hCr, hVl, hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · have hl := valid_root_subj l hVl hBl
      have hr := valid_root_tv r hVr hCr
      rw [hl, hr]

theorem valid_root_s (tr : PDerivTree Cat Token) :
    IsValidTree Token g tr → tr.rootOf = catS →
    tr = surfaceTree ∨ tr = inverseTree := by
  cases tr with
  | leaf A a =>
    intro hvalid hroot
    rcases valid_leaf_cases A a hvalid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
    · exact absurd hroot (by decide)
  | node A B C l r =>
    intro hvalid hroot
    have h' : (⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ :
        ContextFreeRule Token Cat) ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧
        IsValidTree Token g l ∧ IsValidTree Token g r := hvalid
    obtain ⟨hrule, hBl, hCr, hVl, hVr⟩ := h'
    rcases valid_node_cases A B C hrule with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hl := valid_root_subj l hVl hBl
      have hr := valid_root_vp r hVr hCr
      left
      unfold surfaceTree
      rw [hl, hr]
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)
    · have hl := valid_root_sp l hVl hBl
      have hr := valid_root_obj r hVr hCr
      right
      unfold inverseTree
      rw [hl, hr]
    · simp only [PDerivTree.rootOf] at hroot
      exact absurd hroot (by decide)

/-- **Exact classification of the sentence trees.**
A derivation tree of the seven-rule fragment is valid and has root S if and only if it is the
surface parse or the inverse parse of "everybody admires someone". This classifies derivation trees
only, not arbitrary sequences of rewriting steps or parses of English. -/
theorem valid_sentence_trees (tr : PDerivTree Cat Token) :
    (IsValidTree Token g tr ∧ tr.rootOf = catS) ↔
      tr = surfaceTree ∨ tr = inverseTree := by
  constructor
  · rintro ⟨hvalid, hroot⟩
    exact valid_root_s tr hvalid hroot
  · rintro (rfl | rfl)
    · exact ⟨surfaceTree_valid, surfaceTree_root⟩
    · exact ⟨inverseTree_valid, inverseTree_root⟩

/-- **The surface parse is among the valid trees of depth at most 3.**
The surface parse belongs to the set of valid derivation trees of the seven-rule fragment of depth
at most 3 with root S and yield "everybody admires someone". -/
theorem surfaceTree_mem_treesUpTo :
    surfaceTree ∈ treesUpTo Token g 3 catS word := by
  refine (mem_treesUpTo_iff Token g 3 catS word surfaceTree).mpr ?_
  exact ⟨surfaceTree_valid, Nat.le_of_eq surfaceTree_depth, surfaceTree_yield,
    surfaceTree_root⟩

theorem inverseTree_mem_treesUpTo :
    inverseTree ∈ treesUpTo Token g 3 catS word := by
  refine (mem_treesUpTo_iff Token g 3 catS word inverseTree).mpr ?_
  exact ⟨inverseTree_valid, Nat.le_of_eq inverseTree_depth, inverseTree_yield,
    inverseTree_root⟩

/-- **The sentence everybody admires someone is generated by the fragment grammar.**
The fragment has tokens everybody, admires and someone and the rules
$S \to \mathrm{Subj}\ \mathrm{VP}$, $\mathrm{VP} \to \mathrm{TV}\ \mathrm{Obj}$,
$S \to \mathrm{SP}\ \mathrm{Obj}$, $\mathrm{SP} \to \mathrm{Subj}\ \mathrm{TV}$, $\mathrm{Subj} \to$
everybody, $\mathrm{Obj} \to$ someone and $\mathrm{TV} \to$ admires, numbered $0$ to $6$. The
sentence everybody admires someone belongs to the language of the fragment's grammar, with start
symbol S. -/
theorem word_mem_language : word ∈ g.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have p0 : g.Produces [Symbol.nonterminal catS]
      [Symbol.nonterminal catSubj, Symbol.nonterminal catVP] :=
    ⟨ruleOf 0, (by simp [mem_rules_iff] : ruleOf 0 ∈ g.rules),
      ContextFreeRule.Rewrites.head []⟩
  have p4 : g.Produces [Symbol.nonterminal catSubj, Symbol.nonterminal catVP]
      [Symbol.terminal everybodyTok, Symbol.nonterminal catVP] :=
    ⟨ruleOf 4, (by simp [mem_rules_iff] : ruleOf 4 ∈ g.rules),
      ContextFreeRule.Rewrites.head [Symbol.nonterminal catVP]⟩
  have p1 : g.Produces
      [Symbol.terminal everybodyTok, Symbol.nonterminal catVP]
      [Symbol.terminal everybodyTok, Symbol.nonterminal catTV,
        Symbol.nonterminal catObj] :=
    ⟨ruleOf 1, (by simp [mem_rules_iff] : ruleOf 1 ∈ g.rules),
      ContextFreeRule.Rewrites.cons (Symbol.terminal everybodyTok)
        (ContextFreeRule.Rewrites.head [])⟩
  have p6 : g.Produces [Symbol.terminal everybodyTok, Symbol.nonterminal catTV,
        Symbol.nonterminal catObj]
      [Symbol.terminal everybodyTok, Symbol.terminal admiresTok,
        Symbol.nonterminal catObj] :=
    ⟨ruleOf 6, (by simp [mem_rules_iff] : ruleOf 6 ∈ g.rules),
      ContextFreeRule.Rewrites.cons (Symbol.terminal everybodyTok)
        (ContextFreeRule.Rewrites.head [Symbol.nonterminal catObj])⟩
  have p5 : g.Produces [Symbol.terminal everybodyTok, Symbol.terminal admiresTok,
        Symbol.nonterminal catObj]
      [Symbol.terminal everybodyTok, Symbol.terminal admiresTok,
        Symbol.terminal someoneTok] :=
    ⟨ruleOf 5, (by simp [mem_rules_iff] : ruleOf 5 ∈ g.rules),
      ContextFreeRule.Rewrites.cons (Symbol.terminal everybodyTok)
        (ContextFreeRule.Rewrites.cons (Symbol.terminal admiresTok)
          (ContextFreeRule.Rewrites.head []))⟩
  have d := ContextFreeGrammar.Derives.trans
    (ContextFreeGrammar.Produces.single p0)
    (ContextFreeGrammar.Derives.trans
      (ContextFreeGrammar.Produces.single p4)
      (ContextFreeGrammar.Derives.trans
        (ContextFreeGrammar.Produces.single p1)
        (ContextFreeGrammar.Derives.trans
          (ContextFreeGrammar.Produces.single p6)
          (ContextFreeGrammar.Produces.single p5))))
  exact d


end Cslib.Language.CompositionalFragment
