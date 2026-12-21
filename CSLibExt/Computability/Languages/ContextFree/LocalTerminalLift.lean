/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Basic
public import Mathlib.Data.Finset.Union

/-! # Production-local terminal variables in binary rules -/

@[expose] public section

namespace LocalTerminalLift

open Cslib.Language

variable {T N : Type}

local notation "Aux" => (ContextFreeRule T N × T)

/-- **Encoding a symbol in its own production.**
Embed each old variable in the left summand. In an output of length two, represent a terminal
$a$ by a new variable tagged with both the entire production and $a$. Thus equal letters share
a representative inside a rule but not between different rules. For outputs of other lengths,
leave terminal symbols alone. Only tags that occur in compiled rules are active variables.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, Step 5, pp. 107–108, introduces fresh variables for terminals
in binary right sides and shares one variable for two equal terminals in a rule. The tagged
names here implement this allocation without a global choice of fresh identifiers. -/
def encode (r : ContextFreeRule T N) : Symbol T N → Symbol T (N ⊕ Aux)
  | .nonterminal A => .nonterminal (.inl A)
  | .terminal a => if r.output.length = 2 then .nonterminal (.inr (r,a)) else .terminal a

/-- **Rule-local lifting of terminals in all binary right sides.**
Assume decidable equality on the terminals and on the nonterminals of $g$. The compiled
grammar has as nonterminals the nonterminals of $g$ together with all tags $(r, a)$, for $r$
any rule over the nonterminals of $g$ and $a$ any terminal. Its start is the start of $g$,
embedded. Its rules are, for each rule $r$ of $g$: the rule from the embedded left side of $r$
to the right side of $r$ with each symbol replaced by `encode r`; and, only when the right side
of $r$ has exactly two symbols, for each terminal $a$ occurring in that right side, the rule
from the tag $(r, a)$ to the single terminal $a$. These are the only emission rules: a tag
$(r, a)$ for which $r$ is not a two-symbol rule of $g$ containing the terminal $a$ has no rule.
Right sides of other lengths keep their terminals and only rename the old nonterminals.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 5, pp. 107–108, gives replacements for either
mixed order and for equal or distinct terminals. Here each input production supplies its own
namespace, even if the same terminal appears in several productions. -/
abbrev compile (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] :
    ContextFreeGrammar T where
  NT := g.NT ⊕ (ContextFreeRule T g.NT × T)
  initial := .inl g.initial
  rules := g.rules.biUnion fun r =>
    {⟨.inl r.input,r.output.map (encode r)⟩} ∪
      (if r.output.length = 2 then r.output.toFinset.biUnion (fun s => match s with
       | .terminal a => {⟨.inr (r,a),[.terminal a]⟩}
       | .nonterminal _ => ∅) else ∅)

private def decode : Symbol T (N ⊕ Aux) → Symbol T N
  | .nonterminal (.inl A) => .nonterminal A
  | .nonterminal (.inr (_,a)) => .terminal a
  | .terminal a => .terminal a

private theorem roundTrip (r : ContextFreeRule T N) (s : Symbol T N) : decode (encode r s) = s := by
  cases s with
  | nonterminal => rfl
  | terminal => simp [encode]; split <;> rfl

private theorem mapRun {G H : ContextFreeGrammar T} (f : Symbol T G.NT → Symbol T H.NT)
    (sim : ∀ r ∈ G.rules, H.Derives [f (.nonterminal r.input)] (r.output.map f)) {u v}
    (run : G.Derives u v) : H.Derives (u.map f) (v.map f) := by
  induction run with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨r,hr,hp⟩ := h
    obtain ⟨p,q,he,rfl⟩ := hp.exists_parts
    apply ih.trans
    rw [he]
    simpa [List.map_append,List.append_assoc] using
      (((sim r hr).append_left (p.map f)).append_right (q.map f))

variable (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT]

private theorem oldHead {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    (⟨.inl r.input,r.output.map (encode r)⟩ : ContextFreeRule T (compile g).NT) ∈
      (compile g).rules :=
  Finset.mem_biUnion.mpr ⟨_,hr,Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩

private theorem newHead {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (hn : r.output.length = 2)
    {a : T} (ha : .terminal a ∈ r.output) :
    (⟨.inr (r,a),[.terminal a]⟩ : ContextFreeRule T (compile g).NT) ∈ (compile g).rules := by
  apply Finset.mem_biUnion.mpr
  refine ⟨r,hr,Finset.mem_union_right _ ?_⟩
  rw [ite_eq_left hn]
  exact Finset.mem_biUnion.mpr ⟨.terminal a,List.mem_toFinset.mpr ha,Finset.mem_singleton_self _⟩

/-- **Only the owning binary production can activate a terminal tag.**
Assume decidable equality on the terminals and on the nonterminals of $g$. In the compiled
grammar, there is a rule from the tag $(r, a)$ to a word $w$ precisely when $r$ is a rule of
$g$ whose right side has exactly two symbols, $a$ occurs as a terminal in that right side, and
$w$ is the single terminal $a$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, Step 5, pp. 107–108, assigns terminal-producing variables
inside each affected production. This equivalence records the exact finite rule inventory
for the tagged implementation. -/
theorem tag_rule_iff (r : ContextFreeRule T g.NT) (a : T) (w : List (Symbol T (compile g).NT)) :
    (⟨.inr (r, a), w⟩ : ContextFreeRule T (compile g).NT) ∈ (compile g).rules ↔
    r ∈ g.rules ∧ r.output.length = 2 ∧ .terminal a ∈ r.output ∧ w = [.terminal a] := by
  constructor
  · intro h
    obtain ⟨s,hs,hmem⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hmem with hhead | hemit
    · have hbad := congrArg ContextFreeRule.input (Finset.mem_singleton.mp hhead)
      contradiction
    · split at hemit
      · rename_i hlen
        obtain ⟨u,hu,hentry⟩ := Finset.mem_biUnion.mp hemit
        cases u with
        | nonterminal => contradiction
        | terminal b =>
          have he := Finset.mem_singleton.mp hentry
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (congrArg ContextFreeRule.input he))
          exact ⟨hs,hlen,List.mem_toFinset.mp hu,congrArg ContextFreeRule.output he⟩
      · contradiction
  · rintro ⟨hr,hlen,ha,rfl⟩; exact newHead g hr hlen ha

/-- **Expanding a binary rule exposes every original terminal.**
Assume decidable equality on the terminals and on the nonterminals of $g$, and let $r$ be a
rule of $g$ with right side $[u, v]$. Then the compiled grammar contains the rule from the
embedded left side of $r$ to $[\mathrm{encode}_r(u), \mathrm{encode}_r(v)]$; for each terminal
$a$ among $u, v$, it contains the rule from the tag $(r, a)$ to the terminal $a$; and it derives
$[u, v]$, with nonterminals embedded and terminals unchanged, from the embedded left side of $r$.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 3.4.2, Step 5, pp. 107–108, displays the derivations through
the fresh variables. The head and emission rules below refer to this particular source rule. -/
theorem binary_expansion {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    (u v : Symbol T g.NT) (huv : r.output = [u, v]) :
    ((⟨.inl r.input,[encode r u,encode r v]⟩ : ContextFreeRule T (compile g).NT) ∈
      (compile g).rules) ∧
    (∀ a : T, .terminal a ∈ [u, v] →
      (⟨.inr (r,a),[.terminal a]⟩ : ContextFreeRule T (compile g).NT) ∈ (compile g).rules) ∧
    (compile g).Derives [.nonterminal (.inl r.input)] ([u, v].map (mapSymbol Sum.inl)) := by
  have hn : r.output.length = 2 := by simp [huv]
  have h := oldHead g hr
  rw [huv] at h
  have hw (s : Symbol T g.NT) (hs : s ∈ [u, v]) :
      (compile g).Derives [encode r s] [mapSymbol Sum.inl s] := by
    cases s with
    | nonterminal A => rfl
    | terminal a =>
      rw [encode,ite_eq_left hn]
      exact ContextFreeGrammar.Produces.single ⟨_,newHead g hr hn (huv ▸ hs),
        ContextFreeRule.Rewrites.input_output⟩
  refine ⟨h,fun a ha => newHead g hr hn (huv ▸ ha),?_⟩
  have pair := derives_append (hw u (by simp)) (hw v (by simp))
  exact ContextFreeGrammar.Produces.trans_derives ⟨_,h,ContextFreeRule.Rewrites.input_output⟩ pair

private theorem encode_run {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    (compile g).Derives [.nonterminal (.inl r.input)] (r.output.map (mapSymbol Sum.inl)) := by
  by_cases hn : r.output.length = 2
  · obtain ⟨u,v,h⟩ := List.length_eq_two.mp hn
    rw [h]; exact (binary_expansion g hr u v h).2.2
  · have hmap : r.output.map (encode r) = r.output.map (mapSymbol Sum.inl) := by
      apply List.map_congr_left; intro s _; cases s <;> simp [encode,hn]
    have hh := oldHead g hr
    rw [hmap] at hh
    exact ContextFreeGrammar.Produces.single ⟨_,hh,ContextFreeRule.Rewrites.input_output⟩

private theorem decode_run {r : ContextFreeRule T (compile g).NT} (hr : r ∈ (compile g).rules) :
    g.Derives [decode (.nonterminal r.input)] (r.output.map decode) := by
  obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.mp hr
  rcases Finset.mem_union.mp h with h | h
  · obtain rfl := Finset.mem_singleton.mp h
    have he : (s.output.map (encode s)).map decode = s.output := by simp [List.map_map,
      Function.comp_def,roundTrip]
    change g.Derives [.nonterminal s.input] ((s.output.map (encode s)).map decode)
    rw [he]; exact ContextFreeGrammar.Produces.single ⟨_,hs,ContextFreeRule.Rewrites.input_output⟩
  · split at h
    · obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp h
      cases u with
      | nonterminal => contradiction
      | terminal a => obtain rfl := Finset.mem_singleton.mp hu; rfl
    · contradiction

/-- **Production-local terminal lifting preserves the language.**
For any context-free grammar $g$ with decidable equality on its terminals and on its
nonterminals, the compiled grammar generates the same language as $g$: a word of terminals
derives from the start of the compiled grammar precisely when it derives from the start of $g$.
No further hypothesis on $g$ is assumed.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 3.4.2, Step 5, pp. 107–108, preserves the language after terminal
isolation in the already binarized grammar. Here longer rules may remain unchanged, so language
preservation does not by itself assert Chomsky normal form. -/
theorem language_eq : (compile g).language = g.language := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff,ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    have hd := mapRun (G := compile g) (H := g) decode (fun _ => decode_run g) h
    simpa [List.map_map,Function.comp_def,decode] using hd
  · intro h
    have hu := mapRun (G := g) (H := compile g) (mapSymbol Sum.inl) (fun _ => encode_run g) h
    simpa [List.map_map,Function.comp_def] using hu

end LocalTerminalLift
