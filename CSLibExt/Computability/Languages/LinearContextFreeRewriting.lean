/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic

/-!
# Linear context-free rewriting systems

A nonterminal derives a tuple of words whose arity is its *fan-out*. A production has an
ordered list of child occurrences. Its output components are concatenations of terminals
and selected child components; every child component must be used exactly once over all
outputs. Repeated occurrences of one nonterminal are distinct children.

This is the string-tuple form of linear context-free rewriting systems in Vijay-Shanker,
Weir, and Joshi, [Characterizing structural descriptions produced by various grammatical
formalisms](https://aclanthology.org/P87-1015/), §§4.1 and 4.3.
-/

@[expose] public section

namespace Cslib.Language.LCFRS

/-- A tuple of `n` terminal words, with components numbered from zero. -/
abbrev Tuple (T : Type) (n : ℕ) := Fin n → List T

/-- A position consists of a child occurrence and a component of that child's tuple. -/
abbrev Position {N : Type} (fan : N → ℕ) {arity : ℕ} (child : Fin arity → N) :=
  Σ i : Fin arity, Fin (fan (child i))

/-- Concatenate the argument positions mentioned in the output components, ignoring terminals. -/
def positions {T N : Type} {fan : N → ℕ} {arity width : ℕ} {child : Fin arity → N}
    (output : Fin width → List (T ⊕ Position fan child)) : List (Position fan child) :=
  (List.ofFn output).flatten.filterMap Sum.getRight?

/-- A rule specifies its left-hand side, its child nonterminals, and one word pattern per output
component. Its patterns use every component of every child exactly once in total. -/
structure Rule (T : Type) {N : Type} (fan : N → ℕ) where
  /-- The nonterminal whose tuple is produced. -/
  lhs : N
  /-- The number of children of this production, including zero for a constant production. -/
  arity : ℕ
  /-- The nonterminal of each child occurrence. -/
  child : Fin arity → N
  /-- Terminals and argument positions to concatenate for each result component. -/
  output : Fin (fan lhs) → List (T ⊕ Position fan child)
  /-- The result components together neither duplicate nor omit any child component. -/
  linear : (positions output).Nodup ∧ ∀ p, p ∈ positions output

namespace Rule

variable {T N : Type} {fan : N → ℕ}

/-- A separate tuple of the required fan-out for each child occurrence of a rule. -/
abbrev Arguments (r : Rule T fan) := (i : Fin r.arity) → Tuple T (fan (r.child i))

/-- Substitute the child tuples for the argument positions in a rule's output patterns. -/
def apply (r : Rule T fan) (args : r.Arguments) : Tuple T (fan r.lhs) :=
  fun j => (r.output j).flatMap fun
    | .inl a => [a]
    | .inr ⟨i, k⟩ => args i k

end Rule

/-- A string-tuple linear context-free rewriting grammar has finite terminal and nonterminal
alphabets, positive fan-out for each nonterminal, a start symbol of fan-out one, and finitely
many linear non-erasing rules. -/
structure Grammar (T N : Type) where
  /-- The terminal alphabet is finite. -/
  finiteTerminals : Finite T
  /-- The nonterminal alphabet is finite. -/
  finiteNonterminals : Finite N
  /-- Number of components in a tuple derived by each nonterminal. -/
  fanOut : N → ℕ
  /-- Every nonterminal derives tuples with at least one component. -/
  fanOut_pos : ∀ A, 0 < fanOut A
  /-- The designated start nonterminal. -/
  start : N
  /-- Tuples derived by the start symbol consist of a single word. -/
  start_fanOut : fanOut start = 1
  /-- The finite list of productions, with membership independent of order or duplication. -/
  rules : List (Rule T fanOut)

namespace Grammar

variable {T N : Type} (G : Grammar T N)

/-- A tuple is derivable if it is a rule output obtained by substituting independently
derivable tuples for that rule's children. This inductive relation permits only finite
derivations. -/
inductive Derives : (A : N) → Tuple T (G.fanOut A) → Prop
  | rule (r : Rule T G.fanOut) (hr : r ∈ G.rules) (args : r.Arguments)
      (children : ∀ i, Derives (r.child i) (args i)) : Derives r.lhs (r.apply args)

/-- A family assigning a set of tuples to each nonterminal is closed under the productions
if substituting tuples from that family always gives a tuple in the family. -/
def Closed (F : (A : N) → Set (Tuple T (G.fanOut A))) : Prop :=
  ∀ (r : Rule T G.fanOut), r ∈ G.rules → ∀ args : r.Arguments,
    (∀ i, args i ∈ F (r.child i)) → r.apply args ∈ F r.lhs

/-- The derivable tuples form a family closed under every production. -/
theorem closed_derives : G.Closed (fun A => {u | G.Derives A u}) :=
  fun r hr args h => .rule r hr args h

/-- Every derivable tuple lies in any family closed under the grammar's productions. -/
theorem Derives.mem_of_closed {A : N} {u : Tuple T (G.fanOut A)} (h : G.Derives A u)
    {F : (B : N) → Set (Tuple T (G.fanOut B))} (hF : G.Closed F) : u ∈ F A := by
  induction h with
  | rule r hr args _ ih => exact hF r hr args ih

/-- A tuple is derivable if and only if it lies in every family closed under the productions. -/
theorem derives_iff_forall_closed (A : N) (u : Tuple T (G.fanOut A)) :
    G.Derives A u ↔ ∀ F : (B : N) → Set (Tuple T (G.fanOut B)), G.Closed F → u ∈ F A :=
  ⟨fun h _ hF => h.mem_of_closed G hF, fun h => h _ G.closed_derives⟩

/-- The unique coordinate of a tuple of the start symbol. -/
def startIndex : Fin (G.fanOut G.start) := ⟨0, G.fanOut_pos G.start⟩

/-- The language consists of the words derived as one-component tuples at the start symbol. -/
def language : Language T := {w | G.Derives G.start (fun _ => w)}

/-- A word is in the language exactly when it is the start component of some derivable tuple. -/
theorem mem_language_iff (w : List T) : w ∈ G.language ↔
    ∃ u, G.Derives G.start u ∧ u G.startIndex = w := by
  constructor
  · intro h
    exact ⟨fun _ => w, h, rfl⟩
  · rintro ⟨u, h, hw⟩
    have hu : u = fun _ => w := by
      funext i
      have hi : i = G.startIndex := by
        apply Fin.ext
        have hlt : i.val < 1 := i.isLt.trans_le (le_of_eq G.start_fanOut)
        change i.val = 0
        omega
      rw [hi, hw]
    change G.Derives G.start (fun _ => w)
    rw [← hu]
    exact h

end Grammar

/-- A language over a finite terminal type is linear context-free rewriting if it is generated
by a string-tuple LCFRS. -/
def IsLCFRS {T : Type} (L : Language T) : Prop :=
  ∃ (N : Type) (G : Grammar T N), G.language = L

end Cslib.Language.LCFRS

end

public section

namespace Cslib.Language.LCFRS

private abbrev blockFan : Bool → ℕ
  | false => 1
  | true => 2

private theorem finTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Fin.ext (by change i.val = 1; omega))

private theorem singletonChild_linear {T : Type} {w : ℕ}
    (output : Fin w → List (T ⊕ Position blockFan (fun _ : Fin 1 => true)))
    (h : positions output = [⟨0, 0⟩, ⟨0, 1⟩]) :
    (positions output).Nodup ∧ ∀ p, p ∈ positions output := by
  rw [h]
  constructor
  · decide +kernel
  · rintro ⟨i, j⟩
    change Fin 2 at j
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rcases finTwo_cases j with rfl | rfl <;> simp

private abbrev blockJoin : Rule (Fin 4) blockFan where
  lhs := false
  arity := 1
  child := fun _ => true
  output := fun _ => [.inr ⟨0, 0⟩, .inr ⟨0, 1⟩]
  linear := singletonChild_linear _ rfl

private abbrev blockStep : Rule (Fin 4) blockFan where
  lhs := true
  arity := 1
  child := fun _ => true
  output := fun j => if j = 0 then [.inl 0, .inr ⟨0, 0⟩, .inl 1]
    else [.inl 2, .inr ⟨0, 1⟩, .inl 3]
  linear := singletonChild_linear _ rfl

private def blockBase : Rule (Fin 4) blockFan where
  lhs := true
  arity := 0
  child := Fin.elim0
  output := fun _ => []
  linear := ⟨by decide +kernel, fun p => Fin.elim0 p.1⟩

@[reducible] private def cfgArity {T N : Type} : List (Symbol T N) → ℕ
  | [] => 0
  | .terminal _ :: tail => cfgArity tail
  | .nonterminal _ :: tail => cfgArity tail + 1

private def cfgChild {T N : Type} : (rhs : List (Symbol T N)) → Fin (cfgArity rhs) → N
  | [], i => Fin.elim0 i
  | .terminal _ :: tail, i => cfgChild tail i
  | .nonterminal A :: tail, i => Fin.cases A (cfgChild tail) i

private def cfgPattern {T N : Type} : (rhs : List (Symbol T N)) → List (T ⊕ Fin (cfgArity rhs))
  | [] => []
  | .terminal a :: tail => .inl a :: cfgPattern tail
  | .nonterminal _ :: tail =>
    .inr (0 : Fin (cfgArity tail + 1)) :: (cfgPattern tail).map (Sum.map id Fin.succ)

private theorem cfgPattern_indices {T N : Type} (rhs : List (Symbol T N)) :
    (cfgPattern rhs).filterMap Sum.getRight? = List.finRange (cfgArity rhs) := by
  induction rhs with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | terminal a => exact ih
    | nonterminal A =>
      change (0 : Fin (cfgArity tail + 1)) ::
        ((cfgPattern tail).map (Sum.map id Fin.succ)).filterMap Sum.getRight? =
          List.finRange (cfgArity tail + 1)
      simp only [List.filterMap_map, Function.comp_def, Sum.getRight?_map]
      rw [← List.map_filterMap, ih]
      exact List.finRange_succ.symm

private abbrev unitFan {N : Type} (_ : N) := 1

private abbrev cfgPosition {T N : Type} (rhs : List (Symbol T N)) (i : Fin (cfgArity rhs)) :
    Position unitFan (cfgChild rhs) := ⟨i, 0⟩

/-- View an ordinary production as a one-output tuple rule, replacing each nonterminal
occurrence in its right-hand side by a distinct argument position. -/
def Rule.ofContextFree {T N : Type} (r : ContextFreeRule T N) : Rule T (fun _ : N => 1) where
  lhs := r.input
  arity := cfgArity r.output
  child := cfgChild r.output
  output := fun _ => (cfgPattern r.output).map (Sum.map id (cfgPosition r.output))
  linear := by
    have hp : positions (fun _ : Fin 1 =>
        (cfgPattern r.output).map (Sum.map (id : T → T) (cfgPosition r.output))) =
        (List.finRange (cfgArity r.output)).map (cfgPosition r.output) := by
      simp only [positions, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.filterMap_map, Function.comp_def, Sum.getRight?_map]
      rw [← List.map_filterMap, cfgPattern_indices]
    rw [hp]
    have hinj : Function.Injective (cfgPosition r.output) := fun _ _ e => congrArg Sigma.fst e
    constructor
    · exact (List.nodup_finRange _).map hinj
    · rintro ⟨i, j⟩
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- The translated production has the original left-hand nonterminal. -/
@[simp] theorem Rule.ofContextFree_lhs {T N : Type} (r : ContextFreeRule T N) :
    (Rule.ofContextFree r).lhs = r.input := by
  rfl

private def cfgRender {T N : Type} (rhs : List (Symbol T N))
    (words : Fin (cfgArity rhs) → List T) : List T :=
  (cfgPattern rhs).flatMap (Sum.elim (fun a => [a]) words)

private theorem cfgRender_nonterminal {T N : Type} (A : N) (rest : List (Symbol T N))
    (words : Fin (cfgArity (.nonterminal A :: rest)) → List T) :
    cfgRender (.nonterminal A :: rest) words = words (0 : Fin (cfgArity rest + 1)) ++
      cfgRender rest (fun i => words i.succ) := by
  change ((.inr (0 : Fin (cfgArity rest + 1)) ::
    (cfgPattern rest).map (Sum.map id Fin.succ)).flatMap (Sum.elim (fun a => [a]) words)) = _
  simp only [List.flatMap_cons, Sum.elim_inr, List.flatMap_map, cfgRender]
  congr 1
  apply List.flatMap_congr
  intro x _
  cases x <;> rfl

private theorem mem_evalForm_iff_cfgRender {T N : Type} (V : N → Language T)
    (rhs : List (Symbol T N)) (w : List T) : w ∈ evalForm V rhs ↔
      ∃ words, (∀ i, words i ∈ V (cfgChild rhs i)) ∧ cfgRender rhs words = w := by
  induction rhs generalizing w with
  | nil =>
    rw [evalForm_nil, Language.mem_one]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨words, _, h⟩
      exact h.symm
  | cons x rhs ih =>
    rw [evalForm_cons, Language.mem_mul]
    cases x with
    | terminal a =>
      constructor
      · rintro ⟨u, hu, v, hv, huv⟩
        change u = [a] at hu
        subst u
        obtain ⟨words, hw, h⟩ := (ih v).mp hv
        exact ⟨words, hw, (congrArg (a :: ·) h).trans huv⟩
      · rintro ⟨words, h, hw⟩
        exact ⟨[a], rfl, cfgRender rhs words, (ih _).mpr ⟨words, h, rfl⟩, hw⟩
    | nonterminal A =>
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨words, h, hw⟩ := (ih v).mp hv
        refine ⟨Fin.cases u words, ?_, ?_⟩
        · intro i
          change Fin (cfgArity rhs + 1) at i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact hu
          · exact h j
        · rw [cfgRender_nonterminal, Fin.cases_zero]
          congr 1
      · rintro ⟨words, h, hw⟩
        let i : Fin (cfgArity (.nonterminal A :: rhs)) := (0 : Fin (cfgArity rhs + 1))
        refine ⟨words i, h i, cfgRender rhs (fun j => words j.succ), ?_, ?_⟩
        · exact (ih _).mpr ⟨fun j => words j.succ, fun j => h j.succ, rfl⟩
        · rw [cfgRender_nonterminal] at hw
          exact hw

private theorem ofContextFree_apply {T N : Type} (r : ContextFreeRule T N)
    (args : (Rule.ofContextFree r).Arguments) (j : Fin 1) :
    (Rule.ofContextFree r).apply args j = cfgRender r.output (fun i => args i 0) := by
  simp only [Rule.ofContextFree, Rule.apply, cfgRender, List.flatMap_map]
  apply List.flatMap_congr
  intro x _
  cases x <;> rfl

private noncomputable abbrev cfgGrammar {T : Type} (g : ContextFreeGrammar T)
    [Finite T] [Finite g.NT] : Grammar T g.NT where
  finiteTerminals := inferInstance
  finiteNonterminals := inferInstance
  fanOut := fun _ => 1
  fanOut_pos := fun _ => Nat.zero_lt_one
  start := g.initial
  start_fanOut := rfl
  rules := g.rules.toList.map Rule.ofContextFree

/-- Convert a finite context-free grammar to an LCFRS with fan-out one at every nonterminal. -/
noncomputable def Grammar.ofContextFree {T : Type} (g : ContextFreeGrammar T)
    [Finite T] [Finite g.NT] : Grammar T g.NT := cfgGrammar g

/-- The translated grammar has fan-out one at each nonterminal. -/
@[simp] theorem Grammar.ofContextFree_fanOut {T : Type} (g : ContextFreeGrammar T)
    [Finite T] [Finite g.NT] (A : g.NT) : (Grammar.ofContextFree g).fanOut A = 1 := by
  rfl

/-- The translated grammar keeps the initial nonterminal of the context-free grammar. -/
@[simp] theorem Grammar.ofContextFree_start {T : Type} (g : ContextFreeGrammar T)
    [Finite T] [Finite g.NT] : (Grammar.ofContextFree g).start = g.initial := by
  rfl

/-- The fan-out-one embedding preserves the entire language of a finite context-free grammar. -/
theorem Grammar.ofContextFree_language {T : Type} (g : ContextFreeGrammar T)
    [Finite T] [Finite g.NT] : (Grammar.ofContextFree g).language = g.language := by
  ext w
  change (cfgGrammar g).Derives g.initial (fun _ => w) ↔ w ∈ g.language
  constructor
  · intro h
    let F : (A : g.NT) → Set (Tuple T ((cfgGrammar g).fanOut A)) :=
      fun A => {u | u 0 ∈ languageFrom g A}
    have hF : (cfgGrammar g).Closed F := by
      intro r hr args hargs
      change r ∈ g.rules.toList.map Rule.ofContextFree at hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      change (Rule.ofContextFree p).apply args (0 : Fin 1) ∈ languageFrom g p.input
      rw [ofContextFree_apply]
      have hy := (mem_evalForm_iff_cfgRender (languageFrom g) p.output _).mpr
        ⟨fun i => args i 0, hargs, rfl⟩
      have step : g.Produces [.nonterminal p.input] p.output :=
        ⟨p, Finset.mem_toList.mp hp, ContextFreeRule.Rewrites.input_output⟩
      exact step.trans_derives (derives_of_mem_evalForm_languageFrom hy)
    exact h.mem_of_closed (cfgGrammar g) hF
  · let V : g.NT → Language T := fun A => {w | (cfgGrammar g).Derives A (fun _ => w)}
    have hV : IsValuation g V := by
      intro p hp w hw
      obtain ⟨words, h, e⟩ := (mem_evalForm_iff_cfgRender V p.output w).mp hw
      let args : (Rule.ofContextFree p).Arguments := fun i _ => words i
      have hmem : Rule.ofContextFree p ∈ (cfgGrammar g).rules :=
        List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
      have hder := Grammar.Derives.rule (G := cfgGrammar g) (Rule.ofContextFree p) hmem args h
      have he : (Rule.ofContextFree p).apply args = fun _ => w := by
        funext i
        exact (ofContextFree_apply p args i).trans e
      change (cfgGrammar g).Derives p.input (fun _ => w)
      exact he ▸ hder
    intro hw
    exact language_le_of_valuation hV hw

private abbrev blockGrammarImpl : Grammar (Fin 4) Bool where
  finiteTerminals := inferInstance
  finiteNonterminals := inferInstance
  fanOut := blockFan
  fanOut_pos := by intro A; cases A <;> decide
  start := false
  start_fanOut := rfl
  rules := [blockJoin, blockStep, blockBase]

/-- A fan-out-two grammar over four letters. A pair is initially empty and each recursive
production wraps its two components in `0`/`1` and `2`/`3` respectively. The start
production concatenates the two components. -/
def fourBlockGrammar : Grammar (Fin 4) Bool := blockGrammarImpl

/-- The auxiliary nonterminal of the four-block grammar derives pairs of words. -/
@[simp] theorem fourBlockGrammar_fanOut_true : fourBlockGrammar.fanOut true = 2 := by
  rfl

/-- The word `0^n 1^n 2^n 3^n` over `Fin 4`: `n` zeros, then `n` ones, then `n` twos,
and finally `n` threes. -/
@[expose] def fourBlockWord (n : ℕ) : List (Fin 4) :=
  List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 ++ List.replicate n 3

private def blockTuple (n : ℕ) : Tuple (Fin 4) 2 :=
  fun j => if j = 0 then List.replicate n 0 ++ List.replicate n 1
    else List.replicate n 2 ++ List.replicate n 3

private theorem blockBase_apply (args : blockBase.Arguments) :
    blockBase.apply args = blockTuple 0 := by
  funext j
  change Fin 2 at j
  rcases finTwo_cases j with rfl | rfl <;> rfl

private theorem blockStep_apply (n : ℕ) :
    blockStep.apply (fun _ => blockTuple n) = blockTuple (n + 1) := by
  funext j
  change Fin 2 at j
  have moveLast (a : Fin 4) : List.replicate n a ++ [a] = a :: List.replicate n a := by
    rw [← List.replicate_succ', List.replicate_succ]
  rcases finTwo_cases j with rfl | rfl <;>
    simp [Rule.apply, blockStep, blockTuple, List.replicate_succ, List.append_assoc, moveLast]

private theorem blockJoin_apply (n : ℕ) :
    blockJoin.apply (fun _ => blockTuple n) = fun _ => fourBlockWord n := by
  funext j
  simp [Rule.apply, blockJoin, blockTuple, fourBlockWord, List.append_assoc]

private def isBlockShape : (A : Bool) → Tuple (Fin 4) (blockGrammarImpl.fanOut A) → Prop
  | false, u => ∃ n, u = fun _ => fourBlockWord n
  | true, u => ∃ n, u = blockTuple n

private theorem shape_of_fourBlock_derives {A : Bool}
    {u : Tuple (Fin 4) (blockGrammarImpl.fanOut A)}
    (h : blockGrammarImpl.Derives A u) : isBlockShape A u := by
  refine @Grammar.Derives.rec _ _ blockGrammarImpl (fun B t _ => isBlockShape B t) ?_ A u h
  intro r hr args _ ih
  change r ∈ [blockJoin, blockStep, blockBase] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · obtain ⟨n, hn⟩ := ih 0
    have hArgs : args = fun _ => blockTuple n := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hn
    exact ⟨n, hArgs ▸ blockJoin_apply n⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨n, hn⟩ := ih 0
      have hArgs : args = fun _ => blockTuple n := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hn
      exact ⟨n + 1, hArgs ▸ blockStep_apply n⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨0, blockBase_apply args⟩

private theorem fourBlock_derives_pair (n : ℕ) : fourBlockGrammar.Derives true (blockTuple n) := by
  induction n with
  | zero =>
    let args : blockBase.Arguments := fun i => Fin.elim0 i
    have h := Grammar.Derives.rule (G := fourBlockGrammar) blockBase
      (by change blockBase ∈ [blockJoin, blockStep, blockBase]; simp) args (fun i => Fin.elim0 i)
    exact blockBase_apply args ▸ h
  | succ n ih =>
    have h := Grammar.Derives.rule (G := fourBlockGrammar) blockStep
      (by change blockStep ∈ [blockJoin, blockStep, blockBase]; simp)
      (fun _ => blockTuple n) (fun _ => ih)
    exact blockStep_apply n ▸ h

/-- The four-block grammar generates exactly the words `0^n 1^n 2^n 3^n`, including the
empty word. -/
theorem mem_fourBlockGrammar_language_iff (w : List (Fin 4)) : w ∈ fourBlockGrammar.language ↔
    ∃ n, w = fourBlockWord n := by
  constructor
  · intro h
    obtain ⟨n, e⟩ := shape_of_fourBlock_derives h
    exact ⟨n, congrFun e fourBlockGrammar.startIndex⟩
  · rintro ⟨n, rfl⟩
    have h := Grammar.Derives.rule (G := fourBlockGrammar) blockJoin
      (by change blockJoin ∈ [blockJoin, blockStep, blockBase]; simp)
      (fun _ => blockTuple n) (fun _ => fourBlock_derives_pair n)
    change fourBlockGrammar.Derives false (fun _ => fourBlockWord n)
    exact blockJoin_apply n ▸ h

end Cslib.Language.LCFRS
