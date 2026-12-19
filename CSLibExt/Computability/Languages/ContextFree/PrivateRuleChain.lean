/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
public import Mathlib.Data.Finset.Union

/-! # Binarization with a separate chain for each long production -/

@[expose] public section

namespace PrivateRuleChain

open Cslib.Language

variable {T N : Type}
local notation "Aux" => ContextFreeRule T N × List (Symbol T N)
local notation "emb" => mapSymbol (T := T) (Sum.inl (β := Aux))

/-- **The private binary chain expanding a production's right side.**
Start with a left-hand variable and the remaining old symbols. If there are at least three,
emit the first followed by a helper naming the remaining suffix, and continue at that helper.
Store the owner production in every helper name so two different rules with identical tails
never share a chain. At length at most two, emit the remaining symbols in one production. No
terminal is replaced by a terminal-producing variable in this stage.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, proof Step 4, pp. 106–107, displays a fresh chain for each
long right side. The owner/suffix tags implement the fresh variables in the displayed rules. -/
def chain (r : ContextFreeRule T N) (q : N ⊕ Aux) : List (Symbol T N) →
    List (ContextFreeRule T (N ⊕ Aux))
  | x::y::z::xs => ⟨q,[emb x,.nonterminal (.inr (r,y::z::xs))]⟩ ::
      chain r (.inr (r,y::z::xs)) (y::z::xs)
  | w => [⟨q,w.map emb⟩]

/-- **The helper inventory is indexed by proper suffixes of length at least two.**
In emission order, the left sides of the generated rules are the supplied head followed by
one private variable for each eligible proper suffix of the remaining word, longest first.
Empty and one-symbol suffixes do not get variables, and the full right side does not get a
redundant variable. The production tag distinguishes equal suffixes of different owners.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Step 4 of Theorem 3.4.2, pp. 106–107, lists the new variables from the first
unread suffix through the final pair. Here their names describe the suffix they expand. -/
theorem chain_heads (r : ContextFreeRule T N) (q : N ⊕ Aux) (w : List (Symbol T N)) :
    (chain r q w).map ContextFreeRule.input = q :: ((w.tails.drop 1).filter
      (fun s => decide (2 ≤ s.length))).map (fun s => .inr (r,s)) := by
  induction w generalizing q with
  | nil => simp [chain]
  | cons x w ih =>
    cases w with
    | nil => simp [chain]
    | cons y w => cases w with
      | nil => simp [chain]
      | cons z ws =>
        have h := ih (.inr (r,y::z::ws))
        simpa only [chain,List.map_cons,List.tails_cons,List.drop_succ_cons,List.drop_zero,
          List.filter_cons,List.length_cons,Nat.reduceLeDiff,decide_true,
          ite_true,List.cons.injEq,true_and] using congrArg (q :: ·) h

/-- **Binarization without pooling suffixes of different productions.**
Replace every production by its private chain, retaining the original start in the old-variable
summand. For lengths zero, one or two this only renames old variables. All generated right sides
have length at most two, but can contain terminals. The variable type provides names; only
finitely many names occur in the actual finite rule set.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 4, pp. 106–107, replaces long productions and
preserves the language. Unlike Step 5 this construction does not wrap terminals. -/
abbrev compile (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] :
    ContextFreeGrammar T where
  NT := g.NT ⊕ (ContextFreeRule T g.NT × List (Symbol T g.NT))
  initial := .inl g.initial
  rules := g.rules.biUnion fun r => (chain r (.inl r.input) r.output).toFinset

/-- **A fixed number of ordinary context-free rewrites.**
A zero-length computation keeps the sentential form unchanged; at positive length take one
native grammar-production step and continue. Steps may rewrite a variable inside a context;
this predicate does not prescribe a leftmost strategy.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, Step 4, p. 107, explicitly counts the steps replacing one long
production. This predicate expresses the count in native rewrite semantics. -/
def Steps (g : ContextFreeGrammar T) : ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | 0,s,t => s = t
  | k+1,s,t => ∃ u, g.Produces s u ∧ Steps g k u t

private theorem withPrefix {g : ContextFreeGrammar T} {k s t} (h : Steps g k s t) (p) :
    Steps g k (p++s) (p++t) := by
  induction k generalizing s with
  | zero => change s = t at h; subst s; rfl
  | succ k ih => obtain ⟨u,hu,ht⟩ := h; exact ⟨_,hu.append_left p,ih ht⟩

private theorem forget {g : ContextFreeGrammar T} {k s t} (h : Steps g k s t) : g.Derives s t := by
  induction k generalizing s with
  | zero => change s = t at h; subst s; rfl
  | succ k ih => obtain ⟨_,hs,ht⟩ := h; exact hs.trans_derives (ih ht)

private theorem chainFacts (r : ContextFreeRule T N) (w : List (Symbol T N)) (q : N ⊕ Aux) :
    (chain r q w).length = max 1 (w.length-1) ∧ ∀ e ∈ chain r q w, e.output.length ≤ 2 := by
  induction w generalizing q with
  | nil => simp [chain]
  | cons x w ih =>
    cases w with
    | nil => simp [chain]
    | cons y w =>
      cases w with
      | nil => simp [chain]
      | cons z ws =>
        obtain ⟨hl,hbound⟩ := ih (.inr (r,y::z::ws))
        simp only [chain,List.length_cons,List.mem_cons,forall_eq_or_imp] at ⊢
        constructor
        · rw [hl]; simp
        · exact ⟨Nat.le_refl 2,hbound⟩

variable (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT]

private theorem chainSteps (r : ContextFreeRule T g.NT) (w : List (Symbol T g.NT))
    (q : (compile g).NT) (hr : ∀ e ∈ chain r q w, e ∈ (compile g).rules) :
    Steps (compile g) (chain r q w).length [.nonterminal q] (w.map (mapSymbol Sum.inl)) := by
  induction w generalizing q with
  | nil => exact ⟨_,⟨_,hr _ List.mem_cons_self,ContextFreeRule.Rewrites.input_output⟩,rfl⟩
  | cons x w ih =>
    cases w with
    | nil => exact ⟨_,⟨_,hr _ List.mem_cons_self,ContextFreeRule.Rewrites.input_output⟩,rfl⟩
    | cons y w => cases w with
      | nil => exact ⟨_,⟨_,hr _ List.mem_cons_self,ContextFreeRule.Rewrites.input_output⟩,rfl⟩
      | cons z ws =>
        let q' : (compile g).NT := .inr (r,y::z::ws)
        have ht := ih q' (fun e he => hr e (List.mem_cons_of_mem _ he))
        have hh := hr _ (List.mem_cons_self (α := ContextFreeRule T (compile g).NT))
        refine ⟨_,⟨_,hh,ContextFreeRule.Rewrites.input_output⟩,?_⟩
        exact withPrefix (g := compile g) ht [mapSymbol Sum.inl x]

private def decode : Symbol T (N ⊕ Aux) → List (Symbol T N)
  | .terminal a => [.terminal a]
  | .nonterminal (.inl A) => [.nonterminal A]
  | .nonterminal (.inr (_,w)) => w

omit [DecidableEq T] in
private theorem decodeSymbol (x : Symbol T N) : decode (emb x) = [x] := by cases x <;> rfl

private theorem chainBack (r : ContextFreeRule T g.NT) (w : List (Symbol T g.NT))
    (q : (compile g).NT) (hq : g.Derives (decode (.nonterminal q)) w) :
    ∀ e ∈ chain r q w, g.Derives (decode (.nonterminal e.input)) (e.output.flatMap decode) := by
  induction w generalizing q with
  | nil => simpa [chain,decodeSymbol] using hq
  | cons x w ih =>
    cases w with
    | nil => simpa [chain,decodeSymbol] using hq
    | cons y w => cases w with
      | nil => simpa [chain,decodeSymbol] using hq
      | cons z ws =>
        intro e he
        rcases List.mem_cons.mp he with rfl | ht
        · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,decodeSymbol]
          exact hq
        · exact ih (.inr (r,y::z::ws)) (by rfl) _ ht

omit [DecidableEq T] in
private theorem morphRun {G H : ContextFreeGrammar T} (f : Symbol T G.NT → List (Symbol T H.NT))
    (h : ∀ r ∈ G.rules, H.Derives (f (.nonterminal r.input)) (r.output.flatMap f))
    {u v} (hr : G.Derives u v) : H.Derives (u.flatMap f) (v.flatMap f) := by
  induction hr with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨r,hm,he⟩ := hs
    obtain ⟨p,q,hp,rfl⟩ := he.exists_parts
    apply ih.trans
    rw [hp]
    simpa [List.flatMap_append,List.append_assoc] using
      (((h r hm).append_left (p.flatMap f)).append_right (q.flatMap f))

/-- **Width and exact simulation length of a private chain.**
Every compiled rule has at most two output symbols. Each source rule with output length $k$
can realize its original expansion in exactly $\max(1,k-1)$ native steps, with truncated
natural subtraction. This is the length of the designated expansion, not a shortest derivation
among all possible uses of other rules. In particular no additional step is spent on a terminal.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, Step 4, pp. 106–107, counts $k-1$ steps using $k-2$ fresh
variables when $k\ge3$. The combined formula includes the unchanged short rules here. -/
theorem expansion : (∀ e ∈ (compile g).rules, e.output.length ≤ 2) ∧
    ∀ r ∈ g.rules, Steps (compile g) (max 1 (r.output.length-1)) [.nonterminal (.inl r.input)]
      (r.output.map (mapSymbol Sum.inl)) := by
  constructor
  · intro e he
    obtain ⟨r,_,hs⟩ := Finset.mem_biUnion.mp he
    exact (chainFacts r _ _).2 e (List.mem_toFinset.mp hs)
  · intro r hr
    rw [← (chainFacts r r.output (.inl r.input)).1]
    exact chainSteps g r _ _ (fun e he => Finset.mem_biUnion.mpr ⟨r,hr,List.mem_toFinset.mpr he⟩)

private theorem flatSingles {α β : Type*} (f : α → β) (w : List α) :
    (w.flatMap fun a => [f a]) = w.map f := by induction w <;> simp_all

/-- **Binarizing by private chains does not change the terminal language.**
The initial variable derives the same words after all long productions are replaced. In the
reverse simulation each helper represents its owner's unread suffix, so expanding that helper
projects to no old rewrite. Terminal-bearing binary rules, unit rules and empty rules need not
be normalized for this equality. No full Chomsky normal form claim follows from this step alone.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 4, pp. 106–107, preserves the language while
shortening outputs. The proof here projects private helper symbols to entire old suffixes. -/
theorem language_eq : (compile g).language = g.language := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff,ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    have back (e : ContextFreeRule T (compile g).NT) (he : e ∈ (compile g).rules) :
        g.Derives (decode (.nonterminal e.input)) (e.output.flatMap decode) := by
      obtain ⟨r,hr,hs⟩ := Finset.mem_biUnion.mp he
      exact chainBack g r _ _ (ContextFreeGrammar.Produces.single
        ⟨_,hr,ContextFreeRule.Rewrites.input_output⟩) _ (List.mem_toFinset.mp hs)
    have hh := morphRun (G := compile g) (H := g) decode back h
    simpa [List.flatMap_map,decode,flatSingles] using hh
  · intro h
    let f (s : Symbol T g.NT) := [mapSymbol (N' := (compile g).NT) Sum.inl s]
    have forward (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) :
        (compile g).Derives (f (.nonterminal r.input)) (r.output.flatMap f) := by
      simpa [f,flatSingles] using forget ((expansion g).2 r hr)
    have hh := morphRun (G := g) (H := compile g) f forward h
    simpa [List.flatMap_map,f,flatSingles] using hh

end PrivateRuleChain
