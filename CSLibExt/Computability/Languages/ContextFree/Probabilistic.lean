/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.CYK
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic context-free grammars: the inside recurrence

For a fixed finite grammar with bounded derivation depth, normalized rule
choices and the inside recurrence as a sum of derivation weights (Collins,
"The Inside-Outside Algorithm", Section 3), plus the Chi-Geman tightness
counterexample (Chi and Geman, 1998).

A PCFG is a context-free grammar with rule weights `q r >= 0` normalized per
nonterminal: the weights of the rules with input `A` sum to `1` (the source's
`psi(r) = q(r)`). Mathlib's `Derives` is `Prop`-valued, so derivation weights
need a derivation-tree datatype: `PDerivTree` has one leaf per terminal rule
`A -> a` and one binary node per binary rule `A -> B C`. Rules of any other
shape (unit rules `A -> B`, longer or empty bodies) have no trees and add
nothing to `inside`. `inside d A w` is the CYK-shaped sum recurrence, and it
equals the sum of weights of valid trees of depth at most `d` with yield `w`
rooted at `A`. A `PDerivTree` for a word of length `m` has depth at most `m`,
so depth `d >= |w|` already sums the weights of all valid `PDerivTree`s for
`w`. Valid trees give grammar derivations (`tree_yields_of_mem`), but the
converse is not proved: nothing here shows that every derivation of a general
grammar is represented by a `PDerivTree`. Grammar termination and total mass
over unbounded strings need a separate consistency theorem, which is not
claimed here.

The same file carries the Chi-Geman counterexample: the one-nonterminal
grammar `A -> A A` (weight `p = 2 / 3`) and `A -> a` (`q = 1 / 3`) is
normalized per nonterminal, yet the total weight `S (h + 1)` of the trees of
depth at most `h` is at most `1 / 2` for every `h`, so the mass left
uncaptured at every depth cutoff is at least `1 / 2`. The cutoff sums are
computed on one-nonterminal trees (`CGTree`), which are in depth- and
weight-preserving bijection with the derivation trees of the grammar `ambG`
(`ofCGTree`, `toCGTree`), so `S (h + 1)` is the total weight of the valid
`ambG` trees of depth at most `h` (`sum_ambTreesUpTo_weightOf`), and the bound
holds for the grammar itself (`sum_ambTreesUpTo_cgWeightFun_le_half`). No
probability space on derivations is constructed, so this uncaptured mass is
not identified with the probability of an infinite derivation. For `p = 1 / 2`
and `p = 1 / 3` the cutoff sums do tend to `1`.

## Main definitions

* `Cslib.Language.PDerivTree`: derivation trees (leaves and binary nodes).
* `Cslib.Language.IsRuleWeight`, `Cslib.Language.IsNormalized`: rule-weight
  nonnegativity and per-nonterminal normalization.
* `Cslib.Language.inside`: the inside recurrence (CYK-shaped sum).
* `Cslib.Language.treesUpTo`: the finite set of valid trees of depth at most
  `d` with yield `w` rooted at `A`.
* `Cslib.Language.chiGemanS`: the Chi-Geman total-weight sequence.
* `Cslib.Language.ambTreesUpTo`: the valid trees of the Chi-Geman grammar of
  depth at most `h`, of any yield.

## Main results

* `Cslib.Language.inside_eq_treeSum`: the inside recurrence equals the sum
  of derivation weights.
* `Cslib.Language.mem_treesUpTo_iff`: membership unfolds to validity,
  depth, yield and root.
* `Cslib.Language.inside_stable`: depth `d >= |w|` sums every valid
  `PDerivTree` for `w`.
* `Cslib.Language.chiGeman_main_half`: the Chi-Geman bound `S h <= 1 / 2`.
* `Cslib.Language.sum_ambTreesUpTo_weightOf`,
  `Cslib.Language.sum_ambTreesUpTo_cgWeightFun_le_half`: `S (h + 1)` is the
  grammar's total tree weight up to depth `h`, so the bound holds for the PCFG.
* `Cslib.Language.tendsto_chiGemanS_half`, `Cslib.Language.tendsto_chiGemanS_third`:
  the tight boundary cases `p = 1 / 2` and `p = 1 / 3`, where `S h -> 1`.
-/

@[expose] public section

namespace Cslib.Language

/-- Derivation trees for binary/terminal rules: a leaf records a terminal
rule `A -> a`, a node records a binary rule `A -> B C` with subtrees. -/
inductive PDerivTree (NT T : Type*) where
  | leaf : NT → T → PDerivTree NT T
  | node : NT → NT → NT → PDerivTree NT T → PDerivTree NT T → PDerivTree NT T
deriving DecidableEq

/-- **Root of a derivation tree.**
A derivation tree is either a leaf labelled by a nonterminal $A$ and a terminal $a$, or a node
labelled by nonterminals $A, B, C$ with two subtrees. Its root is the nonterminal $A$ in both cases.
-/
def PDerivTree.rootOf {NT T : Type*} (t : PDerivTree NT T) : NT :=
  match t with
  | .leaf A _ => A
  | .node A _ _ _ _ => A

/-- **Yield of a derivation tree.**
A derivation tree is either a leaf labelled by a nonterminal $A$ and a terminal $a$, or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree. Its yield is the one-letter word
$a$ for a leaf, and the concatenation of the yields of the left and right subtrees, in that order,
for a node. -/
def PDerivTree.yieldOf {NT T : Type*} (t : PDerivTree NT T) : List T :=
  match t with
  | .leaf _ a => [a]
  | .node _ _ _ l r => l.yieldOf ++ r.yieldOf

/-- **Depth of a derivation tree.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. The depth of a derivation
tree is $1$ for a leaf, and one more than the larger of the depths of its two subtrees for a node.
-/
def PDerivTree.depthOf {NT T : Type*} (t : PDerivTree NT T) : ℕ :=
  match t with
  | .leaf _ _ => 1
  | .node _ _ _ l r => 1 + max l.depthOf r.depthOf

/-- **Weight of a derivation tree.**
For weights $q$ on context-free rules, the weight of a binary derivation tree is the product of the
weights of the rules it uses: a leaf for the rule $A \to a$ has weight $q(A \to a)$, and a node for
the rule $A \to B\,C$ with subtrees $l$ and $r$ has weight $q(A \to B\,C)\, w(l)\, w(r)$. -/
def PDerivTree.weightOf {NT T : Type*} (q : ContextFreeRule T NT → ℝ) (t : PDerivTree NT T) :
    ℝ :=
  match t with
  | .leaf A a => q ⟨A, [Symbol.terminal a]⟩
  | .node A B C l r =>
      q ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ *
        l.weightOf q * r.weightOf q

/-- **Every derivation tree yields a nonempty word.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. The yield of every derivation
tree is a nonempty word. -/
theorem PDerivTree.yieldOf_ne_nil {NT T : Type*} (t : PDerivTree NT T) : t.yieldOf ≠ [] := by
  induction t with
  | leaf _ _ => simp [PDerivTree.yieldOf]
  | node _ _ _ l r ihl _ =>
      simp only [PDerivTree.yieldOf, Ne, List.append_eq_nil_iff,
        not_and_or]
      exact Or.inl ihl

/-- **A derivation tree is no deeper than its yield is long.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. The depth of a leaf is $1$,
and the depth of a node is one more than the larger depth of its subtrees. For every derivation
tree, its depth is at most the length of its yield. -/
theorem PDerivTree.depthOf_le_length {NT T : Type*} (t : PDerivTree NT T) :
    t.depthOf ≤ t.yieldOf.length := by
  induction t with
  | leaf _ _ => rfl
  | node _ _ _ l r ihl ihr =>
      have h1 : 0 < l.yieldOf.length :=
        List.length_pos_iff.mpr l.yieldOf_ne_nil
      have h2 : 0 < r.yieldOf.length :=
        List.length_pos_iff.mpr r.yieldOf_ne_nil
      simp only [PDerivTree.depthOf, PDerivTree.yieldOf, List.length_append]
      omega

/-- **Rule weights.**
A weighting $q$ of the rules of a context-free grammar $g$ is a rule weight when $q(r) \ge 0$ for
every rule $r$ of $g$. -/
def IsRuleWeight (T : Type*) (g : ContextFreeGrammar T)
    (q : ContextFreeRule T g.NT → ℝ) : Prop :=
  ∀ r ∈ g.rules, 0 ≤ q r

/-- **Normalized PCFG.**
Rule weights $q$ on a context-free grammar are normalized if $q(r) \ge 0$ for every rule $r$ of the
grammar and, for every nonterminal $A$, the weights of the grammar's rules with left side $A$ sum to
one (Chi and Geman, 1998). -/
def IsNormalized (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) : Prop :=
  IsRuleWeight T g q ∧
    ∀ A : g.NT, ∑ r ∈ g.rules.filter (fun r => r.input = A), q r = 1

/-- **Binary rule bodies of a nonterminal.**
For a context-free grammar whose terminals and nonterminals have decidable equality, and a
nonterminal $A$, the binary rule bodies of $A$ form the finite set of pairs $(B, C)$ of nonterminals
such that $A \to B\,C$ is a rule of the grammar. Rules of $A$ with other right-hand sides contribute
nothing. -/
def binRules (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (A : g.NT) : Finset (g.NT × g.NT) :=
  (g.rules.filter (fun r => r.input = A)).biUnion fun r =>
    match r.output with
    | [Symbol.nonterminal B, Symbol.nonterminal C] => {(B, C)}
    | _ => ∅

/-- **Leaf trees contributing to the inside value.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a nonterminal $A$ and a
word $w$, the set of leaf trees is the singleton containing the leaf for $A \to a$ when $w$ is the
one-letter word $a$ and $A \to a$ is a rule of the grammar, and is empty in every other case
(including the empty word and words of length at least two). -/
def leafTrees (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (A : g.NT) (w : List T) :
    Finset (PDerivTree g.NT T) :=
  match w with
  | [a] =>
      if ⟨A, [Symbol.terminal a]⟩ ∈ g.rules then {PDerivTree.leaf A a}
      else ∅
  | _ => ∅

/-- **Leaf weight in the inside recurrence.**
For a context-free grammar, real rule weights $q$, a nonterminal $A$ and a word $w$, the leaf weight
of $A$ on $w$ is $q(A \to a)$ if $w$ is the one-letter word $a$ and $A \to a$ is a rule of the
grammar, and $0$ otherwise. -/
def leafWeight (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (A : g.NT)
    (w : List T) : ℝ :=
  match w with
  | [a] =>
      if ⟨A, [Symbol.terminal a]⟩ ∈ g.rules then
        q ⟨A, [Symbol.terminal a]⟩
      else 0
  | _ => 0

/-- **Inside recurrence.**
For a context-free grammar with rule weights $q$, the inside value $\beta_d(A, w)$ of a nonterminal
$A$ on a string $w$ at depth bound $d$ is defined by $\beta_0 = 0$ and

$$\beta_{d+1}(A, w) = [w = a,\ A \to a \text{ a rule}]\, q(A \to a) + \sum_{A \to B\,C} \ \sum_{w =
u v,\ u, v \ne \varepsilon} q(A \to B\,C)\, \beta_d(B, u)\, \beta_d(C, v),$$

where the first term is present only when $w$ is a single terminal $a$ and $A \to a$ is a rule of
the grammar, and the sum runs over the binary rules of the grammar with left side $A$ and the splits
of $w$ into two nonempty parts. -/
def inside (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) : ℕ → g.NT →
    List T → ℝ
  | 0, _, _ => 0
  | d + 1, A, w =>
      leafWeight T g q A w +
        ∑ p ∈ binRules T g A, ∑ k ∈ Finset.range (w.length + 1),
          if w.take k = [] ∨ w.drop k = [] then 0
          else
            q ⟨A, [Symbol.nonterminal p.1, Symbol.nonterminal p.2]⟩ *
              inside T g q d p.1 (w.take k) *
                inside T g q d p.2 (w.drop k)

/-- **Inside recurrence at successor depth.**
For a context-free grammar with rule weights $q$, a nonterminal $A$ and a word $w$, the
depth-$(d+1)$ inside weight is $\beta_{d+1}(A, w) = \ell(A, w) + \sum_{A \to B C} \sum_{k=0}^{|w|}
q(A \to BC)\, \beta_d(B, w_{<k})\, \beta_d(C, w_{\ge k})$, where the $k$ terms with $w_{<k}$ or
$w_{\ge k}$ empty are $0$, and the leaf weight $\ell(A, w)$ is $q(A \to a)$ when $w$ is a single
terminal $a$ with that rule in the grammar, and $0$ otherwise. -/
theorem inside_succ (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (d : ℕ) (A : g.NT)
    (w : List T) :
    inside T g q (d + 1) A w = leafWeight T g q A w +
      ∑ p ∈ binRules T g A, ∑ k ∈ Finset.range (w.length + 1),
        (if w.take k = [] ∨ w.drop k = [] then 0
        else
          q ⟨A, [Symbol.nonterminal p.1, Symbol.nonterminal p.2]⟩ *
            inside T g q d p.1 (w.take k) *
            inside T g q d p.2 (w.drop k)) := rfl

/-- **Trees for one binary rule at one split position.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For nonterminals $A, B, C$, a
word $w$, a split point $k$ and finite sets $L$ and $R$ of trees, the trees at split $k$ form the
empty set if the prefix $w_{<k}$ or the suffix $w_{\ge k}$ is empty, and otherwise the set of nodes
for $A \to B\,C$ with left subtree in $L$ and right subtree in $R$. -/
def splitTreeAt (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (A B C : g.NT) (w : List T) (k : ℕ)
    (L R : Finset (PDerivTree g.NT T)) : Finset (PDerivTree g.NT T) :=
  if w.take k = [] ∨ w.drop k = [] then ∅
  else
    (L ×ˢ R).image fun p => PDerivTree.node A B C p.1 p.2

/-- **Valid trees of bounded depth with given root and yield.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. The bounded
tree set for a depth bound $d$, a nonterminal $A$ and a word $w$ is defined by recursion on $d$: it
is empty for $d = 0$, and for $d + 1$ it is the union of the leaf for $A \to a$ (when $w$ is the
single terminal $a$ and $A \to a$ is a rule) with all nodes for rules $A \to B\,C$ of the grammar,
over all split points $k$ of $w$ into a nonempty prefix $w_{<k}$ and a nonempty suffix $w_{\ge k}$,
whose left subtree lies in the set for $d$, $B$ and $w_{<k}$ and whose right subtree lies in the set
for $d$, $C$ and $w_{\ge k}$. It consists exactly of the valid trees of depth at most $d$ with root
$A$ and yield $w$. -/
def treesUpTo (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] : ℕ → g.NT → List T → Finset (PDerivTree g.NT T)
  | 0, _, _ => ∅
  | d + 1, A, w =>
      leafTrees T g A w ∪
        (binRules T g A).biUnion fun p =>
          (Finset.range (w.length + 1)).biUnion fun k =>
            splitTreeAt T g A p.1 p.2 w k
              (treesUpTo T g d p.1 (w.take k))
              (treesUpTo T g d p.2 (w.drop k))

/-- **Trees for one binary rule over all split positions.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For a depth bound $d$, nonterminals $A, B, C$ and
a word $w$, the split trees form the union over all split points $0 \le k \le |w|$ with nonempty
prefix $w_{<k}$ and nonempty suffix $w_{\ge k}$ of the nodes for $A \to B\,C$ whose left subtree
lies in the bounded tree set of $B$ on $w_{<k}$ and whose right subtree lies in that of $C$ on
$w_{\ge k}$. -/
def splitTrees (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (d : ℕ) (A B C : g.NT) (w : List T) :
    Finset (PDerivTree g.NT T) :=
  (Finset.range (w.length + 1)).biUnion fun k =>
    splitTreeAt T g A B C w k (treesUpTo T g d B (w.take k))
      (treesUpTo T g d C (w.drop k))

/-- **Branch trees contributing to the inside value.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For a depth bound $d$, a nonterminal $A$ and a
word $w$, the branch trees form the union, over all rules $A \to B\,C$ of the grammar and all split
points $0 \le k \le |w|$ with the prefix $w_{<k}$ and the suffix $w_{\ge k}$ both nonempty, of the
trees for $A \to B\,C$ whose left subtree is a valid tree of depth at most $d$ with root $B$ and
yield $w_{<k}$ and whose right subtree is one with root $C$ and yield $w_{\ge k}$. -/
def branchTrees (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T) :
    Finset (PDerivTree g.NT T) :=
  (binRules T g A).biUnion fun p => splitTrees T g d A p.1 p.2 w

/-- **Total weight of the bounded tree set.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a real
weight $q(r)$ on each rule $r$, the weight of a leaf $A \to a$ is $q(A \to a)$, and the weight of a
node is $q(A \to B\,C)$ times the weights of its two subtrees. For a depth bound $d$, a nonterminal
$A$ and a word $w$, the bounded tree set is the finite set of valid trees of depth at most $d$ with
root $A$ and yield $w$. The bounded tree sum for $d$, $A$ and $w$ is the sum of the weights of all
trees in the bounded tree set: the valid trees of depth at most $d$ with root $A$ and yield $w$. -/
def treeSum (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (d : ℕ) (A : g.NT)
    (w : List T) : ℝ :=
  ∑ t ∈ treesUpTo T g d A w, t.weightOf q

/-- **Valid derivation trees.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A leaf for $A \to a$ is valid
when $A \to a$ is a rule of the grammar. A node for $A \to B\,C$ is valid when $A \to B\,C$ is a
rule of the grammar, its left subtree has root $B$, its right subtree has root $C$, and both
subtrees are valid. -/
def IsValidTree (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] : PDerivTree g.NT T → Prop
  | .leaf A a => ⟨A, [Symbol.terminal a]⟩ ∈ g.rules
  | .node A B C l r =>
      ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈ g.rules ∧
        l.rootOf = B ∧ r.rootOf = C ∧ IsValidTree T g l ∧ IsValidTree T g r

/-- **Binary rule bodies are exactly the binary rules.**
For a context-free grammar whose terminals and nonterminals have decidable equality and nonterminals
$A, B, C$, the pair $(B, C)$ is a binary rule body of $A$ if and only if $A \to B\,C$ is a rule of
the grammar. -/
theorem mem_binRules_iff (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) (B C : g.NT) :
    (B, C) ∈ binRules T g A ↔
      ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈ g.rules := by
  constructor
  · intro h
    rw [binRules, Finset.mem_biUnion] at h
    obtain ⟨r, hr, hmem⟩ := h
    rw [Finset.mem_filter] at hr
    have hmem' : (B, C) ∈ match r.output with
        | [Symbol.nonterminal B', Symbol.nonterminal C'] => {(B', C')}
        | _ => ∅ := hmem
    obtain ⟨input, output⟩ := r
    cases output with
    | nil =>
        dsimp only at hmem'
        exact absurd hmem' (Finset.notMem_empty _)
    | cons s rest =>
        cases s with
        | terminal _ =>
            dsimp only at hmem'
            exact absurd hmem' (Finset.notMem_empty _)
        | nonterminal B' =>
            cases rest with
            | nil =>
                dsimp only at hmem'
                exact absurd hmem' (Finset.notMem_empty _)
            | cons s₂ rest₂ =>
                cases s₂ with
                | terminal _ =>
                    dsimp only at hmem'
                    exact absurd hmem' (Finset.notMem_empty _)
                | nonterminal C' =>
                    cases rest₂ with
                    | nil =>
                        dsimp only at hmem'
                        rw [Finset.mem_singleton] at hmem'
                        have hB : B = B' := congrArg Prod.fst hmem'
                        have hC : C = C' := congrArg Prod.snd hmem'
                        subst hB
                        subst hC
                        have hrIn : input = A := hr.2
                        rw [← hrIn]
                        exact hr.1
                    | cons _ _ =>
                        dsimp only at hmem'
                        exact absurd hmem' (Finset.notMem_empty _)
  · intro h
    rw [binRules, Finset.mem_biUnion]
    refine ⟨⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨h, rfl⟩
    · exact Finset.mem_singleton_self _

/-- **Characterization of branch trees.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. A tree $t$ is a branch tree of $A$ on $w$ at depth
bound $d$ if and only if there are nonterminals $B, C$, a split point $0 \le k \le |w|$ and trees
$l, r$ such that $A \to B\,C$ is a rule of the grammar, the prefix $w_{<k}$ and the suffix $w_{\ge
k}$ are both nonempty, $l$ lies in the bounded tree set of $B$ on $w_{<k}$ at depth $d$, $r$ lies in
the bounded tree set of $C$ on $w_{\ge k}$ at depth $d$, and $t$ is the node for $A \to B\,C$ with
subtrees $l$ and $r$. -/
theorem mem_branchTrees_iff (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T)
    (t : PDerivTree g.NT T) :
    t ∈ branchTrees T g d A w ↔
      ∃ B C k l r, ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ ∈
        g.rules ∧ k ∈ Finset.range (w.length + 1) ∧ w.take k ≠ [] ∧
        w.drop k ≠ [] ∧ l ∈ treesUpTo T g d B (w.take k) ∧
        r ∈ treesUpTo T g d C (w.drop k) ∧
        t = PDerivTree.node A B C l r := by
  constructor
  · intro h
    rw [branchTrees, Finset.mem_biUnion] at h
    obtain ⟨⟨B, C⟩, hBC, hsplit⟩ := h
    rw [mem_binRules_iff] at hBC
    rw [splitTrees, Finset.mem_biUnion] at hsplit
    obtain ⟨k, hk, hmem⟩ := hsplit
    by_cases hempty : w.take k = [] ∨ w.drop k = []
    · rcases hempty with h | h <;> simp [h, splitTreeAt] at hmem
    · push Not at hempty
      simp only [splitTreeAt, hempty.1, hempty.2, or_self, ite_false] at hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨⟨l, r⟩, hprod, rfl⟩ := hmem
      rw [Finset.mem_product] at hprod
      exact ⟨B, C, k, l, r, hBC, hk, hempty.1, hempty.2, hprod.1, hprod.2,
        rfl⟩
  · rintro ⟨B, C, k, l, r, hBC, hk, hne1, hne2, hl, hr, rfl⟩
    rw [branchTrees, Finset.mem_biUnion]
    refine ⟨⟨B, C⟩, mem_binRules_iff T g A B C |>.mpr hBC, ?_⟩
    rw [splitTrees, Finset.mem_biUnion]
    refine ⟨k, hk, ?_⟩
    simp only [splitTreeAt, hne1, hne2, or_self, ite_false]
    rw [Finset.mem_image]
    exact ⟨⟨l, r⟩, Finset.mem_product.mpr ⟨hl, hr⟩, rfl⟩

/-- **The bounded tree set at depth zero is empty.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For every nonterminal $A$ and word $w$, the
bounded tree set at depth $0$ is empty, since every tree has depth at least $1$. -/
theorem treesUpTo_zero (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) (w : List T) :
    treesUpTo T g 0 A w = ∅ := rfl

/-- **The bounded tree set at depth d + 1.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For every $d$, $A$ and $w$, the bounded tree set
at depth $d + 1$ is the union of the leaf trees of $A$ on $w$ (the leaf for $A \to a$ when $w$ is
the single terminal $a$ and $A \to a$ is a rule, and none otherwise) and the branch trees of $A$ on
$w$ at depth $d$ (the nodes for rules $A \to B\,C$ over splits of $w$ into nonempty parts, with
subtrees from the bounded tree sets at depth $d$). -/
theorem treesUpTo_succ (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T) :
    treesUpTo T g (d + 1) A w =
      leafTrees T g A w ∪ branchTrees T g d A w := rfl

/-- **No leaf tree yields the empty word.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a nonterminal $A$ and a
word $w$, the leaf trees are the leaf for $A \to a$ when $w$ is the single terminal $a$ and $A \to
a$ is a rule of the grammar, and nothing otherwise. For the empty word the set of leaf trees is
empty. -/
theorem leafTrees_nil (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) :
    leafTrees T g A [] = ∅ := rfl

/-- **Leaf trees of a one-letter word.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a nonterminal $A$ and a
terminal $a$, the set of leaf trees of $A$ on the one-letter word $a$ is the singleton containing
the leaf for $A \to a$ if $A \to a$ is a rule of the grammar, and is empty otherwise. -/
theorem leafTrees_singleton (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) (a : T) :
    leafTrees T g A [a] =
      if ⟨A, [Symbol.terminal a]⟩ ∈ g.rules then {PDerivTree.leaf A a}
      else ∅ := rfl

/-- **No leaf tree yields a word of length two or more.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a nonterminal $A$ and a
word $w$, the leaf trees are the leaf for $A \to a$ when $w$ is the single terminal $a$ and $A \to
a$ is a rule of the grammar, and nothing otherwise. For a word with at least two letters, the set of
leaf trees is empty. -/
theorem leafTrees_cons_cons (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) (a b : T)
    (rest : List T) : leafTrees T g A (a :: b :: rest) = ∅ := rfl

/-- **The inside value at depth zero.**
Consider a context-free grammar whose terminals and nonterminals have decidable equality. Given real
rule weights $q$, the inside value $I_d(A, w)$ is defined by recursion on $d$: $I_0(A, w) = 0$, and
$I_{d+1}(A, w)$ is the leaf weight of $A$ on $w$ (which is $q(A \to a)$ if $w$ is a single terminal
$a$ and $A \to a$ is a rule, and $0$ otherwise) plus the sum, over all rules $A \to B\,C$ of the
grammar and all split points $0 \le k \le |w|$ for which the prefix $w_{<k}$ and the suffix $w_{\ge
k}$ are both nonempty, of $q(A \to B\,C)\, I_d(B, w_{<k})\, I_d(C, w_{\ge k})$. Rules of other
shapes contribute nothing. For every nonterminal $A$ and word $w$, $I_0(A, w) = 0$. -/
theorem inside_zero (T : Type*) (g : ContextFreeGrammar T) [DecidableEq T]
    [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ) (A : g.NT)
    (w : List T) : inside T g q 0 A w = 0 := rfl

/-- **Membership in the bounded tree set.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. A tree
belongs to the bounded tree set for depth bound $d$, nonterminal $A$ and word $w$ if and only if it
is valid, its depth is at most $d$, its yield is $w$ and its root is $A$. -/
theorem mem_treesUpTo_iff (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T)
    (t : PDerivTree g.NT T) :
    t ∈ treesUpTo T g d A w ↔
      IsValidTree T g t ∧ t.depthOf ≤ d ∧ t.yieldOf = w ∧ t.rootOf = A := by
  induction d generalizing A w t with
  | zero =>
      rw [treesUpTo_zero T g A w]
      simp only [Finset.notMem_empty, false_iff]
      intro h
      obtain ⟨-, hd, -, -⟩ := h
      have h1 : 1 ≤ t.depthOf := by
        cases t with
        | leaf _ _ => exact Nat.le_refl 1
        | node _ _ _ _ _ => exact Nat.le_add_right 1 _
      omega
  | succ d ih =>
      constructor
      · intro h
        have hU : t ∈ leafTrees T g A w ∨ t ∈ branchTrees T g d A w := by
          rw [treesUpTo_succ T g d A w] at h
          exact Finset.mem_union.mp h
        rcases hU with hleaf | hbranch
        · cases w with
          | nil =>
              rw [leafTrees_nil] at hleaf
              exact absurd hleaf (Finset.notMem_empty _)
          | cons a rest =>
              cases rest with
              | nil =>
                  rw [leafTrees_singleton] at hleaf
                  by_cases hR : ⟨A, [Symbol.terminal a]⟩ ∈ g.rules
                  · simp only [hR, ite_true, Finset.mem_singleton] at hleaf
                    subst hleaf
                    refine ⟨hR, ?_, rfl, rfl⟩
                    simp only [PDerivTree.depthOf]
                    omega
                  · simp only [hR, ite_false] at hleaf
                    exact absurd hleaf (Finset.notMem_empty _)
              | cons b rest =>
                  rw [leafTrees_cons_cons] at hleaf
                  exact absurd hleaf (Finset.notMem_empty _)
        · rw [mem_branchTrees_iff T g d A w t] at hbranch
          obtain ⟨B, C, k, l, r, hBC, -, hne1, hne2, hl, hr, rfl⟩ := hbranch
          obtain ⟨hVl, hdl, hyl, hrl⟩ := (ih _ _ _).mp hl
          obtain ⟨hVr, hdr, hyr, hrr⟩ := (ih _ _ _).mp hr
          refine ⟨⟨hBC, hrl, hrr, hVl, hVr⟩, ?_, ?_, rfl⟩
          · simp only [PDerivTree.depthOf]
            have hmax : max l.depthOf r.depthOf ≤ d :=
              Nat.max_le.mpr ⟨hdl, hdr⟩
            omega
          · simp only [PDerivTree.yieldOf, hyl, hyr]
            exact List.take_append_drop k w
      · rintro ⟨hV, hd, hy, hroot⟩
        rw [treesUpTo_succ T g d A w, Finset.mem_union]
        cases t with
        | leaf A' a =>
            refine Or.inl ?_
            simp only [PDerivTree.yieldOf] at hy
            simp only [PDerivTree.rootOf] at hroot
            subst hy
            have hroot' : A = A' := hroot.symm
            subst hroot'
            have hV' : ⟨A, [Symbol.terminal a]⟩ ∈ g.rules := hV
            rw [leafTrees_singleton, ite_eq_left hV', Finset.mem_singleton]
        | node A' B C l r =>
            refine Or.inr ?_
            simp only [PDerivTree.yieldOf] at hy
            simp only [PDerivTree.rootOf] at hroot
            simp only [PDerivTree.depthOf] at hd
            obtain ⟨hBC, hBl, hCr, hVl, hVr⟩ := hV
            have hroot' : A = A' := hroot.symm
            subst hroot'
            rw [mem_branchTrees_iff T g d A w (PDerivTree.node A B C l r)]
            have htake : w.take l.yieldOf.length = l.yieldOf := by
              conv_lhs => rw [← hy]
              exact List.take_left
            have hdrop : w.drop l.yieldOf.length = r.yieldOf := by
              conv_lhs => rw [← hy]
              exact List.drop_left
            have hmax : max l.depthOf r.depthOf ≤ d := by omega
            have hdl : l.depthOf ≤ d := (Nat.max_le.mp hmax).1
            have hdr : r.depthOf ≤ d := (Nat.max_le.mp hmax).2
            have hlen : (l.yieldOf ++ r.yieldOf).length = w.length := by
              rw [hy]
            refine ⟨B, C, l.yieldOf.length, l, r, hBC, ?_, ?_, ?_, ?_, ?_,
              rfl⟩
            · rw [Finset.mem_range]
              have hle : l.yieldOf.length ≤ w.length := by
                rw [← hlen, List.length_append]
                exact Nat.le_add_right _ _
              omega
            · rw [htake]
              exact l.yieldOf_ne_nil
            · rw [hdrop]
              exact r.yieldOf_ne_nil
            · rw [htake]
              exact (ih _ _ _).mpr ⟨hVl, hdl, rfl, hBl⟩
            · rw [hdrop]
              exact (ih _ _ _).mpr ⟨hVr, hdr, rfl, hCr⟩

/-- **The leaf weight is the total weight of the leaf trees.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. For a real weight $q(r)$ on
each rule $r$, the weight of a leaf $A \to a$ is $q(A \to a)$, and the weight of a node is $q(A \to
B\,C)$ times the weights of its two subtrees. The leaf weight of $A$ on $w$ is $q(A \to a)$ if $w$
is a single terminal $a$ and $A \to a$ is a rule, and $0$ otherwise. For all real rule weights,
nonterminals $A$ and words $w$, the leaf weight equals the sum of the weights of the leaf trees of
$A$ on $w$. -/
theorem leafWeight_eq_sum (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ)
    (A : g.NT) (w : List T) :
    leafWeight T g q A w =
      ∑ t ∈ leafTrees T g A w, t.weightOf q := by
  cases w with
  | nil =>
      have hW : leafWeight T g q A [] = 0 := by simp [leafWeight]
      rw [leafTrees_nil, hW, Finset.sum_empty]
  | cons a rest =>
      cases rest with
      | nil =>
          by_cases hR : ⟨A, [Symbol.terminal a]⟩ ∈ g.rules
          · have hW : leafWeight T g q A [a] =
                q ⟨A, [Symbol.terminal a]⟩ := by simp [leafWeight, hR]
            have hT : leafTrees T g A [a] = {PDerivTree.leaf A a} := by
              simp [leafTrees_singleton, hR]
            rw [hW, hT, Finset.sum_singleton, PDerivTree.weightOf]
          · have hW : leafWeight T g q A [a] = 0 := by
              simp [leafWeight, hR]
            have hT : leafTrees T g A [a] = ∅ := by
              simp [leafTrees_singleton, hR]
            rw [hW, hT, Finset.sum_empty]
      | cons b rest =>
          have hW : leafWeight T g q A (a :: b :: rest) = 0 := by
            simp [leafWeight]
          rw [leafTrees_cons_cons T g A a b rest, hW, Finset.sum_empty]

/-- **Split trees are nodes with the given labels.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. The split trees for nonterminals $A, B, C$, a
depth bound $d$ and a word $w$ are the trees for $A \to B\,C$ obtained from a split of $w$ into
nonempty prefix and suffix and trees from the bounded tree sets of $B$ on the prefix and $C$ on the
suffix. Every split tree is a node labelled $A, B, C$ with some left and right subtrees. -/
theorem mem_splitTrees_node (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A B C : g.NT) (w : List T)
    (t : PDerivTree g.NT T) (ht : t ∈ splitTrees T g d A B C w) :
    ∃ l r, t = PDerivTree.node A B C l r := by
  rw [splitTrees, Finset.mem_biUnion] at ht
  obtain ⟨k, -, hmem⟩ := ht
  simp only [splitTreeAt] at hmem
  by_cases h : w.take k = [] ∨ w.drop k = []
  · simp only [h, ite_true, Finset.notMem_empty] at hmem
  · simp only [h, ite_false, Finset.mem_image] at hmem
    obtain ⟨⟨l, r⟩, -, rfl⟩ := hmem
    exact ⟨l, r, rfl⟩

/-- **Splits at different positions give disjoint trees.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For nonterminals $A, B, C$, a depth bound $d$, a
word $w$ and a split point $k \le |w|$, the trees at split $k$ are the nodes for $A \to B\,C$ whose
left subtree lies in the bounded tree set of $B$ on $w_{<k}$ and whose right subtree lies in that of
$C$ on $w_{\ge k}$, or none if the prefix or the suffix is empty. For two different split points
$k_1 \ne k_2$, both at most $|w|$, the two sets of trees are disjoint. -/
theorem splitTreeAt_disjoint (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A B C : g.NT) (w : List T)
    (k₁ k₂ : ℕ) (h₁ : k₁ ∈ Finset.range (w.length + 1))
    (h₂ : k₂ ∈ Finset.range (w.length + 1)) (hne : k₁ ≠ k₂) :
    Disjoint
      (splitTreeAt T g A B C w k₁ (treesUpTo T g d B (w.take k₁))
        (treesUpTo T g d C (w.drop k₁)))
      (splitTreeAt T g A B C w k₂ (treesUpTo T g d B (w.take k₂))
        (treesUpTo T g d C (w.drop k₂))) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [splitTreeAt] at ht1 ht2
  by_cases h1 : w.take k₁ = [] ∨ w.drop k₁ = []
  · simp only [h1, ite_true, Finset.notMem_empty] at ht1
  · by_cases h2 : w.take k₂ = [] ∨ w.drop k₂ = []
    · simp only [h2, ite_true, Finset.notMem_empty] at ht2
    · simp only [h1, h2, ite_false, Finset.mem_image] at ht1 ht2
      obtain ⟨⟨l₁, r₁⟩, hprod1, rfl⟩ := ht1
      obtain ⟨⟨l₂, r₂⟩, hprod2, hEq⟩ := ht2
      cases hEq
      rw [Finset.mem_product] at hprod1 hprod2
      have hy1 := ((mem_treesUpTo_iff T g d B _ _).mp hprod1.1).2.2.1
      have hy2 := ((mem_treesUpTo_iff T g d B _ _).mp hprod2.1).2.2.1
      have hkk : w.take k₁ = w.take k₂ := by rw [← hy1, hy2]
      have hk1 : k₁ ≤ w.length := by
        rw [Finset.mem_range] at h₁
        omega
      have hk2 : k₂ ≤ w.length := by
        rw [Finset.mem_range] at h₂
        omega
      have hlen : (w.take k₁).length = (w.take k₂).length := by rw [hkk]
      rw [List.length_take, List.length_take, Nat.min_eq_left hk1,
        Nat.min_eq_left hk2] at hlen
      exact hne hlen

/-- Let `α` have decidable equality, let the map `(l, r) ↦ node l r` be injective on
pairs, and let `f (node l r) = c * f l * f r` hold for every `l` and `r`. Then the sum
of `f` over the image of `L ×ˢ R` under `(l, r) ↦ node l r` factors as
`c * (∑ l ∈ L, f l) * (∑ r ∈ R, f r)`. -/
private theorem sum_image_node_mul {α : Type*} [DecidableEq α] (node : α → α → α)
    (hnode : Function.Injective2 node) (f : α → ℝ) (c : ℝ)
    (hf : ∀ l r, f (node l r) = c * f l * f r) (L R : Finset α) :
    ∑ t ∈ (L ×ˢ R).image (fun p => node p.1 p.2), f t =
      c * (∑ l ∈ L, f l) * (∑ r ∈ R, f r) := by
  rw [Finset.sum_image (g := fun p : α × α => node p.1 p.2) hnode.uncurry.injOn,
    Finset.sum_product]
  simp only [hf]
  rw [← Finset.sum_mul_sum, ← Finset.mul_sum]

/-- **One split position contributes the product of inside values.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a real
weight $q(r)$ on each rule $r$, the weight of a leaf $A \to a$ is $q(A \to a)$, and the weight of a
node is $q(A \to B\,C)$ times the weights of its two subtrees. For a depth bound $d$, a nonterminal
$A$ and a word $w$, the bounded tree set is the finite set of valid trees of depth at most $d$ with
root $A$ and yield $w$. Given real rule weights $q$, the inside value $I_d(A, w)$ is defined by
recursion on $d$: $I_0(A, w) = 0$, and $I_{d+1}(A, w)$ is the leaf weight of $A$ on $w$ (which is
$q(A \to a)$ if $w$ is a single terminal $a$ and $A \to a$ is a rule, and $0$ otherwise) plus the
sum, over all rules $A \to B\,C$ of the grammar and all split points $0 \le k \le |w|$ for which the
prefix $w_{<k}$ and the suffix $w_{\ge k}$ are both nonempty, of $q(A \to B\,C)\, I_d(B, w_{<k})\,
I_d(C, w_{\ge k})$. Rules of other shapes contribute nothing. Suppose that at depth $d$ the inside
value equals the total weight of the bounded tree set for every nonterminal and every word. Then,
for nonterminals $A, B, C$, a word $w$ and a split point $k$, the term $q(A \to B\,C)\, I_d(B,
w_{<k})\, I_d(C, w_{\ge k})$ (taken to be $0$ if $w_{<k}$ or $w_{\ge k}$ is empty) equals the total
weight of the trees at split $k$, the nodes for $A \to B\,C$ with left subtree in the bounded tree
set of $B$ on $w_{<k}$ and right subtree in that of $C$ on $w_{\ge k}$. -/
theorem splitTreeAt_sum (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ)
    (d : ℕ) (A B C : g.NT) (w : List T) (k : ℕ)
    (hIH : ∀ X : g.NT, ∀ u : List T,
      inside T g q d X u = treeSum T g q d X u) :
    (if w.take k = [] ∨ w.drop k = [] then (0 : ℝ)
      else
        q ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩ *
          inside T g q d B (w.take k) * inside T g q d C (w.drop k)) =
      ∑ t ∈ splitTreeAt T g A B C w k
        (treesUpTo T g d B (w.take k))
        (treesUpTo T g d C (w.drop k)), t.weightOf q := by
  by_cases h : w.take k = [] ∨ w.drop k = []
  · simp only [ite_true, splitTreeAt, h, ite_true, Finset.sum_empty]
  · simp only [h, ite_false, splitTreeAt, ite_false]
    rw [hIH B (w.take k), hIH C (w.drop k)]
    simp only [treeSum]
    have hnode_inj : Function.Injective2 (PDerivTree.node (T := T) A B C) := by
      intro _ _ _ _ h
      cases h
      exact ⟨rfl, rfl⟩
    rw [sum_image_node_mul (PDerivTree.node A B C) hnode_inj (PDerivTree.weightOf q)
      (q ⟨A, [Symbol.nonterminal B, Symbol.nonterminal C]⟩) (fun _ _ => rfl)
      (treesUpTo T g d B (w.take k)) (treesUpTo T g d C (w.drop k))]

/-- **Shape of the leaf trees.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. If $t$ is a leaf tree of $A$
on $w$, then there is a terminal $a$ such that $w$ is the one-letter word $a$, $t$ is the leaf for
$A \to a$, and $A \to a$ is a rule of the grammar. -/
theorem mem_leafTrees_form (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (A : g.NT) (w : List T)
    (t : PDerivTree g.NT T) (ht : t ∈ leafTrees T g A w) :
    ∃ a, w = [a] ∧ t = PDerivTree.leaf A a ∧
      ⟨A, [Symbol.terminal a]⟩ ∈ g.rules := by
  cases w with
  | nil =>
      rw [leafTrees_nil] at ht
      exact absurd ht (Finset.notMem_empty _)
  | cons a rest =>
      cases rest with
      | nil =>
          rw [leafTrees_singleton] at ht
          by_cases hR : ⟨A, [Symbol.terminal a]⟩ ∈ g.rules
          · simp only [hR, ite_true, Finset.mem_singleton] at ht
            exact ⟨a, rfl, ht, hR⟩
          · simp only [hR, ite_false, Finset.notMem_empty] at ht
      | cons b rest =>
          rw [leafTrees_cons_cons] at ht
          exact absurd ht (Finset.notMem_empty _)

/-- **Leaf trees and branch trees are disjoint.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. For a
nonterminal $A$ and a word $w$, the leaf trees are the leaf for $A \to a$ when $w$ is the single
terminal $a$ and $A \to a$ is a rule, and nothing otherwise; the branch trees at depth bound $d$ are
trees whose root is a node. For every $d$, $A$ and $w$, the two sets are disjoint. -/
theorem leaf_branch_disjoint (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T) :
    Disjoint (leafTrees T g A w) (branchTrees T g d A w) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  obtain ⟨a, rfl, rfl, -⟩ := mem_leafTrees_form T g A _ t ht1
  rw [mem_branchTrees_iff T g d A [a] (PDerivTree.leaf A a)] at ht2
  obtain ⟨B, C, k, l, r, -, -, -, -, -, -, hEq⟩ := ht2
  cases hEq

/-- **Branch trees for different rule bodies are disjoint.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. For a depth bound $d$, a nonterminal $A$, a word
$w$ and a binary rule body $(B, C)$ of $A$, the split trees are the trees $A \to B\,C$ whose left
subtree lies in the bounded tree set of $B$ on a nonempty prefix of $w$ and whose right subtree lies
in the bounded tree set of $C$ on the complementary nonempty suffix. Split trees for different
binary rule bodies of $A$ are pairwise disjoint. -/
theorem branchTrees_pairwise (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T) :
    Set.PairwiseDisjoint (↑(binRules T g A) : Set (g.NT × g.NT))
      (fun p => splitTrees T g d A p.1 p.2 w) := by
  intro x hx y hy hne
  obtain ⟨B₁, C₁⟩ := x
  obtain ⟨B₂, C₂⟩ := y
  refine Finset.disjoint_left.mpr ?_
  intro t ht1 ht2
  obtain ⟨l₁, r₁, hEq₁⟩ := mem_splitTrees_node T g d A B₁ C₁ w t ht1
  obtain ⟨l₂, r₂, hEq₂⟩ := mem_splitTrees_node T g d A B₂ C₂ w t ht2
  rw [hEq₁] at hEq₂
  cases hEq₂
  exact hne rfl

/-- **Inside values equal sums of derivation weights.**
For a context-free grammar with terminal and binary rules and any real rule weights $q$ (no
normalization assumed), the inside value of nonterminal $A$, word $w$ and depth bound $d$ equals the
sum, over all valid derivation trees of depth at most $d$ rooted at $A$ with yield $w$, of the
product of the weights of the rules used. -/
theorem inside_eq_treeSum (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ)
    (d : ℕ) (A : g.NT) (w : List T) :
    inside T g q d A w = treeSum T g q d A w := by
  induction d generalizing A w with
  | zero =>
      rw [inside_zero T g q A w, treeSum, treesUpTo_zero T g A w,
        Finset.sum_empty]
  | succ d ih =>
      rw [inside_succ T g q d A w, treeSum, treesUpTo_succ T g d A w,
        Finset.sum_union (leaf_branch_disjoint T g d A w)]
      congr 1
      · exact leafWeight_eq_sum T g q A w
      · rw [branchTrees, Finset.sum_biUnion (branchTrees_pairwise T g d A w)]
        apply Finset.sum_congr rfl
        intro p _
        obtain ⟨B, C⟩ := p
        rw [splitTrees]
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro k _
          exact splitTreeAt_sum T g q d A B C w k (fun X u => ih X u)
        · intro k₁ hk₁ k₂ hk₂ hne
          exact splitTreeAt_disjoint T g d A B C w k₁ k₂ hk₁ hk₂ hne

/-- **The bounded tree set stabilizes at the length of the word.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. Since a tree with yield $w$ has depth at most
$|w|$, for every $d \ge |w|$ the bounded tree set for $d$, $A$ and $w$ equals the bounded tree set
for $|w|$, $A$ and $w$. -/
theorem treesUpTo_stable (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T)
    (hd : w.length ≤ d) :
    treesUpTo T g d A w = treesUpTo T g w.length A w := by
  ext t
  rw [mem_treesUpTo_iff, mem_treesUpTo_iff]
  constructor
  · rintro ⟨hV, hdd, hy, hroot⟩
    refine ⟨hV, ?_, hy, hroot⟩
    have hle : t.depthOf ≤ t.yieldOf.length := t.depthOf_le_length
    have hlen2 : t.yieldOf.length = w.length := congrArg List.length hy
    omega
  · rintro ⟨hV, hdw, hy, hroot⟩
    exact ⟨hV, by omega, hy, hroot⟩

/-- **The inside recurrence stabilizes at the length of the word.**
Consider a context-free grammar whose terminals and nonterminals have decidable equality. Given real
rule weights $q$, the inside value $I_d(A, w)$ is defined by recursion on $d$: $I_0(A, w) = 0$, and
$I_{d+1}(A, w)$ is the leaf weight of $A$ on $w$ (which is $q(A \to a)$ if $w$ is a single terminal
$a$ and $A \to a$ is a rule, and $0$ otherwise) plus the sum, over all rules $A \to B\,C$ of the
grammar and all split points $0 \le k \le |w|$ for which the prefix $w_{<k}$ and the suffix $w_{\ge
k}$ are both nonempty, of $q(A \to B\,C)\, I_d(B, w_{<k})\, I_d(C, w_{\ge k})$. Rules of other
shapes contribute nothing. For every nonterminal $A$, every word $w$ and every $d \ge |w|$, $I_d(A,
w) = I_{|w|}(A, w)$: depth $|w|$ already sums the weights of all derivation trees for $w$, since a
tree of yield $w$ has depth at most $|w|$. -/
theorem inside_stable (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ)
    (d : ℕ) (A : g.NT) (w : List T) (hd : w.length ≤ d) :
    inside T g q d A w = inside T g q w.length A w := by
  rw [inside_eq_treeSum, inside_eq_treeSum, treeSum, treeSum,
    treesUpTo_stable T g d A w hd]

/-- **Valid trees have nonnegative weight under nonnegative rule weights.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. For a real
weight $q(r)$ on each rule $r$, the weight of a leaf $A \to a$ is $q(A \to a)$, and the weight of a
node is $q(A \to B\,C)$ times the weights of its two subtrees. If $q(r) \ge 0$ for every rule $r$ of
the grammar, then every valid tree has nonnegative weight. -/
theorem weightOf_nonneg_of_valid (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (q : ContextFreeRule T g.NT → ℝ)
    (h : IsRuleWeight T g q) (t : PDerivTree g.NT T)
    (hV : IsValidTree T g t) : 0 ≤ t.weightOf q := by
  have aux : ∀ s : PDerivTree g.NT T, IsValidTree T g s → 0 ≤ s.weightOf q := by
    intro s
    induction s with
    | leaf A' a =>
        intro hVs
        simp only [PDerivTree.weightOf]
        exact h _ hVs
    | node A' B C l r ihl ihr =>
        intro hVs
        obtain ⟨hr, -, -, hVl, hVr⟩ := hVs
        simp only [PDerivTree.weightOf]
        exact mul_nonneg (mul_nonneg (h _ hr) (ihl hVl)) (ihr hVr)
  exact aux t hV

/-- **Valid trees give grammar derivations.**
For a context-free grammar with nonterminals $N$ and terminals $\Sigma$, a derivation tree is either
a leaf labelled by a nonterminal $A$ and a terminal $a$ (standing for the rule $A \to a$), or a node
labelled by nonterminals $A, B, C$ with a left and a right subtree (standing for the rule $A \to
B\,C$). The root of a tree is $A$ in both cases, and its yield is the word $a$ for a leaf and the
concatenation of the yields of the left and right subtrees for a node. A tree is valid for the
grammar when every leaf's rule $A \to a$ and every node's rule $A \to B\,C$ is a rule of the grammar
and, at every node, the left subtree has root $B$ and the right subtree has root $C$. The depth of a
leaf is $1$, and the depth of a node is one more than the larger depth of its subtrees. For a depth
bound $d$, a nonterminal $A$ and a word $w$, the bounded tree set is the finite set of valid trees
of depth at most $d$ with root $A$ and yield $w$. If a tree lies in the bounded tree set for some
depth bound $d$, nonterminal $A$ and word $w$, then the grammar derives $w$ from $A$. -/
theorem tree_yields_of_mem (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (d : ℕ) (A : g.NT) (w : List T)
    (t : PDerivTree g.NT T) (ht : t ∈ treesUpTo T g d A w) :
    Yields g [Symbol.nonterminal A] w := by
  have hmem := (mem_treesUpTo_iff T g d A w t).mp ht
  have aux : ∀ s : PDerivTree g.NT T, IsValidTree T g s →
      Yields g [Symbol.nonterminal s.rootOf] s.yieldOf := by
    intro s
    induction s with
    | leaf A' a =>
        intro hVs
        exact yields_of_rule hVs (Yields.terminal a Yields.nil)
    | node A' B C l r ihl ihr =>
        intro hVs
        obtain ⟨hr, hBl, hCr, hVl, hVr⟩ := hVs
        have hcat := Yields.append (ihl hVl) (ihr hVr)
        rw [hBl, hCr] at hcat
        exact yields_of_rule hr hcat
  have h := aux t hmem.1
  rw [hmem.2.2.1, hmem.2.2.2] at h
  exact h

/-- **A positive inside value implies acceptance by the CYK table.**
Let a context-free grammar in Chomsky normal form have terminals and nonterminals with decidable
equality, and let $q$ be any real rule weights. Given real rule weights $q$, the inside value
$I_d(A, w)$ is defined by recursion on $d$: $I_0(A, w) = 0$, and $I_{d+1}(A, w)$ is the leaf weight
of $A$ on $w$ (which is $q(A \to a)$ if $w$ is a single terminal $a$ and $A \to a$ is a rule, and
$0$ otherwise) plus the sum, over all rules $A \to B\,C$ of the grammar and all split points $0 \le
k \le |w|$ for which the prefix $w_{<k}$ and the suffix $w_{\ge k}$ are both nonempty, of $q(A \to
B\,C)\, I_d(B, w_{<k})\, I_d(C, w_{\ge k})$. Rules of other shapes contribute nothing. If $w$ is a
nonempty word and $I_d(A, w) > 0$ for some $d$, then $A$ belongs to the cell of the CYK table for
the whole word $w$, that is, $A$ derives $w$. -/
theorem mem_cykCell_of_inside_pos (T : Type*) (g : ContextFreeGrammar T)
    [DecidableEq T] [DecidableEq g.NT] (hg : IsChomskyNormalForm g)
    (q : ContextFreeRule T g.NT → ℝ) (d : ℕ) (A : g.NT) (w : List T)
    (hw : w ≠ []) (h : 0 < inside T g q d A w) :
    A ∈ cykCell g w.length w := by
  by_cases hE : treesUpTo T g d A w = ∅
  · rw [inside_eq_treeSum, treeSum, hE, Finset.sum_empty] at h
    exact absurd h (lt_irrefl _)
  · have hne : (treesUpTo T g d A w).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hE
    obtain ⟨t, ht⟩ := hne
    exact (mem_cykCell_iff hg w.length hw le_rfl).mpr
      (tree_yields_of_mem T g d A w t ht)

/-- **The ambiguous two-rule grammar.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The word $a\,a\,a$ has two different derivation trees
in it. -/
def ambG : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩,
    ⟨(), [Symbol.terminal ()]⟩}

/-- Decidable equality on the nonterminals of the example grammar. -/
instance : DecidableEq ambG.NT := inferInstanceAs (DecidableEq Unit)

/-- **The right-associated parse of aaa.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Its right-associated derivation tree for $a\,a\,a$ is
the node for $A \to A\,A$ whose left subtree is a leaf $A \to a$ and whose right subtree is the node
for $A \to A\,A$ with two leaves $A \to a$; it groups the word as $a\,(a\,a)$. -/
def ambT₁ : PDerivTree ambG.NT Unit :=
  PDerivTree.node ambG.initial ambG.initial ambG.initial
    (PDerivTree.leaf ambG.initial ())
    (PDerivTree.node ambG.initial ambG.initial ambG.initial
      (PDerivTree.leaf ambG.initial ())
      (PDerivTree.leaf ambG.initial ()))

/-- **The left-associated parse of aaa.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Its left-associated derivation tree for $a\,a\,a$ is
the node for $A \to A\,A$ whose left subtree is the node for $A \to A\,A$ with two leaves $A \to a$,
and whose right subtree is a leaf $A \to a$; it groups the word as $(a\,a)\,a$. -/
def ambT₂ : PDerivTree ambG.NT Unit :=
  PDerivTree.node ambG.initial ambG.initial ambG.initial
    (PDerivTree.node ambG.initial ambG.initial ambG.initial
      (PDerivTree.leaf ambG.initial ())
      (PDerivTree.leaf ambG.initial ()))
    (PDerivTree.leaf ambG.initial ())

/-- **The two parses of aaa are different.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Its right-associated derivation tree for $a\,a\,a$,
grouping it as $a\,(a\,a)$, and its left-associated derivation tree, grouping it as $(a\,a)\,a$, are
different trees. -/
theorem ambT_ne : ambT₁ ≠ ambT₂ := by decide

/-- **Both parses yield aaa.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Both the right-associated tree, grouping $a\,(a\,a)$,
and the left-associated tree, grouping $(a\,a)\,a$, have yield exactly the three-letter word
$a\,a\,a$. -/
theorem ambT_yield : ambT₁.yieldOf = [(), (), ()] ∧
    ambT₂.yieldOf = [(), (), ()] := by decide

/-- **Both parses of aaa have depth at most any d ≥ 3.**
Consider the grammar $A \to A A$, $A \to a$ and its two derivation trees for $aaa$: $a (a a)$ and
$(a a) a$. For every $d \ge 3$, both are valid derivation trees rooted at $A$ with yield $aaa$ and
depth at most $d$. -/
theorem ambT_mem (d : ℕ) (hd : 3 ≤ d) :
    ambT₁ ∈ treesUpTo Unit ambG d ambG.initial [(), (), ()] ∧
      ambT₂ ∈ treesUpTo Unit ambG d ambG.initial [(), (), ()] := by
  have h1 : ambT₁ ∈ treesUpTo Unit ambG 3 ambG.initial [(), (), ()] := by decide
  have h2 : ambT₂ ∈ treesUpTo Unit ambG 3 ambG.initial [(), (), ()] := by decide
  have e1 : treesUpTo Unit ambG 3 ambG.initial [(), (), ()] ⊆
      treesUpTo Unit ambG d ambG.initial [(), (), ()] := by
    intro t ht
    rw [mem_treesUpTo_iff Unit ambG 3 ambG.initial [(), (), ()] t] at ht
    rw [mem_treesUpTo_iff Unit ambG d ambG.initial [(), (), ()] t]
    obtain ⟨hV, hdd, hy, hroot⟩ := ht
    exact ⟨hV, by omega, hy, hroot⟩
  exact ⟨e1 h1, e1 h2⟩

/-- **The inside value of an ambiguous word counts both parses.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. For a real weight $q(r)$ on each rule $r$, the weight
of a leaf $A \to a$ is $q(A \to a)$, and the weight of a node is $q(A \to B\,C)$ times the weights
of its two subtrees. Given real rule weights $q$, the inside value $I_d(A, w)$ is defined by
recursion on $d$: $I_0(A, w) = 0$, and $I_{d+1}(A, w)$ is the leaf weight of $A$ on $w$ (which is
$q(A \to a)$ if $w$ is a single terminal $a$ and $A \to a$ is a rule, and $0$ otherwise) plus the
sum, over all rules $A \to B\,C$ of the grammar and all split points $0 \le k \le |w|$ for which the
prefix $w_{<k}$ and the suffix $w_{\ge k}$ are both nonempty, of $q(A \to B\,C)\, I_d(B, w_{<k})\,
I_d(C, w_{\ge k})$. Rules of other shapes contribute nothing. If $q$ is nonnegative on the rules of
the grammar, then the weight of the right-associated tree for $a\,a\,a$ plus the weight of the
left-associated tree is at most $I_3(A, a\,a\,a)$. -/
theorem amb_two_trees_le (q : ContextFreeRule Unit ambG.NT → ℝ)
    (h : IsRuleWeight Unit ambG q) :
    ambT₁.weightOf q + ambT₂.weightOf q ≤
      inside Unit ambG q 3 ambG.initial [(), (), ()] := by
  rw [inside_eq_treeSum]
  simp only [treeSum]
  have hpair : ambT₁.weightOf q + ambT₂.weightOf q =
      ∑ x ∈ ({ambT₁, ambT₂} : Finset (PDerivTree ambG.NT Unit)),
        x.weightOf q := by
    rw [Finset.sum_insert (by simp [ambT_ne]), Finset.sum_singleton]
  rw [hpair]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ _
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (ambT_mem 3 le_rfl).1
    · exact (ambT_mem 3 le_rfl).2
  · intro i hi _
    have hiV : IsValidTree Unit ambG i :=
      ((mem_treesUpTo_iff Unit ambG 3 () [(), (), ()] i).mp hi).1
    exact weightOf_nonneg_of_valid Unit ambG q h i hiV

/-- **The constant-one weights on the example grammar.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The constant-one weight function gives every rule the
weight $1$. -/
def badWeightFun : ContextFreeRule Unit ambG.NT → ℝ := fun _ => 1

/-- **The constant-one weights sum to two.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Under the constant-one weight function, the weights of
the rules with left-hand side $A$ sum to $2$, not $1$. The identity between the inside recurrence
and the sum of tree weights still applies to these weights, since it assumes no normalization. -/
theorem badWeight_sum :
    ∑ r ∈ ambG.rules.filter (fun r => r.input = ambG.initial), badWeightFun r = 2 := by
  have hF : ambG.rules.filter (fun r => r.input = ambG.initial) = ambG.rules := by
    decide
  rw [hF]
  simp [ambG, badWeightFun]

/-- **The constant-one weights are not normalized.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Rule weights are normalized when they are nonnegative
on the rules and, for every nonterminal, the weights of the rules with that left-hand side sum to
$1$. The constant-one weights are not normalized: the two rules for $A$ have total weight $2$. -/
theorem badWeight_not_normalized : ¬ IsNormalized Unit ambG badWeightFun := by
  intro h
  have hsum := h.2 ambG.initial
  rw [badWeight_sum] at hsum
  norm_num at hsum

/-- **The ambiguous example grammar is in Chomsky normal form.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. It is in Chomsky normal form: every rule has the form
$X \to Y\,Z$ for nonterminals $Y, Z$ or $X \to b$ for a terminal $b$ (no rule has an empty
right-hand side). -/
theorem ambG_cnf : IsChomskyNormalForm ambG := by
  have hrules : ambG.rules =
      {⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩,
        ⟨(), [Symbol.terminal ()]⟩} := rfl
  constructor
  · intro r hr
    rw [hrules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨ambG.initial, ambG.initial, rfl⟩
    · exact Or.inr (Or.inl ⟨(), rfl⟩)
  · right
    intro r hr
    rw [hrules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp

/-! ## The Chi-Geman counterexample -/

open Filter Topology

/-- **One-nonterminal derivation trees.**
A one-nonterminal tree is a finite binary tree: either a leaf, standing for the rule $A \to a$, or a
node with a left and a right subtree, standing for the rule $A \to A\,A$. Every such tree is finite,
which is how termination of a derivation is represented. -/
inductive CGTree where
  | leaf : CGTree
  | node : CGTree → CGTree → CGTree
deriving DecidableEq

/-- **Depth of a one-nonterminal tree.**
For a one-nonterminal binary tree, the depth is $1$ for a leaf, and one more than the larger of the
depths of its two subtrees for a node. -/
def CGTree.depth : CGTree → ℕ
  | .leaf => 1
  | .node l r => 1 + max l.depth r.depth

/-- **Weight of a one-nonterminal tree.**
For reals $p$ and $q$, the weight of a one-nonterminal binary tree is $q$ for a leaf, and $p$ times
the weights of its two subtrees for a node; so a tree with $m$ nodes and $m + 1$ leaves has weight
$p^m q^{m+1}$. -/
def CGTree.weight (p q : ℝ) : CGTree → ℝ
  | .leaf => q
  | .node l r => p * l.weight p q * r.weight p q

/-- **The binary trees of depth at most h.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. The finite set of trees of depth at most $h$ is defined by recursion: it is empty for $h
= 0$, and for $h + 1$ it consists of the leaf and all nodes whose two subtrees lie in the set for
$h$. -/
def cgTrees : ℕ → Finset CGTree
  | 0 => ∅
  | (h + 1) => {CGTree.leaf} ∪
      ((cgTrees h) ×ˢ (cgTrees h)).image fun p => CGTree.node p.1 p.2

/-- **Total weight of one-nonterminal trees of bounded depth.**
A one-nonterminal tree is either a leaf or a node with two subtrees; its weight for real numbers $p$
and $q$ is $q$ for a leaf and $p$ times the weights of the two subtrees for a node. For a natural
number $h$, the total weight is the sum of the weights of all one-nonterminal trees of depth at most
$h$. -/
def cgTotal (p q : ℝ) (h : ℕ) : ℝ :=
  ∑ t ∈ cgTrees h, t.weight p q

/-- **No binary tree has depth zero.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. The set of one-nonterminal trees of depth at most $0$ is empty, since every tree has
depth at least $1$. -/
theorem cgTrees_zero : cgTrees 0 = ∅ := rfl

/-- **Binary trees of depth at most h + 1.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. For every $h$, the set of one-nonterminal trees of depth at most $h + 1$ consists of the
leaf together with all nodes whose two subtrees are trees of depth at most $h$. -/
theorem cgTrees_succ (h : ℕ) :
    cgTrees (h + 1) = {CGTree.leaf} ∪
      ((cgTrees h) ×ˢ (cgTrees h)).image
        fun p => CGTree.node p.1 p.2 := rfl

/-- **Membership in the bounded binary trees is a depth bound.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. A one-nonterminal tree belongs to the set of trees of depth at most $h$ if and only if
its depth is at most $h$. -/
theorem mem_cgTrees_iff (h : ℕ) (t : CGTree) :
    t ∈ cgTrees h ↔ t.depth ≤ h := by
  induction h generalizing t with
  | zero =>
      rw [cgTrees_zero]
      simp only [Finset.notMem_empty, false_iff]
      intro hd
      cases t with
      | leaf =>
          simp only [CGTree.depth] at hd
          omega
      | node _ _ =>
          simp only [CGTree.depth] at hd
          omega
  | succ h ih =>
      constructor
      · intro ht
        rw [cgTrees_succ h, Finset.mem_union] at ht
        rcases ht with ht | ht
        · rw [Finset.mem_singleton] at ht
          subst ht
          simp only [CGTree.depth]
          omega
        · rw [Finset.mem_image] at ht
          obtain ⟨⟨l, r⟩, hprod, rfl⟩ := ht
          rw [Finset.mem_product] at hprod
          have hl := (ih l).mp hprod.1
          have hr := (ih r).mp hprod.2
          simp only [CGTree.depth]
          omega
      · intro hd
        cases t with
        | leaf =>
            rw [cgTrees_succ h, Finset.mem_union]
            exact Or.inl (Finset.mem_singleton_self _)
        | node l r =>
            have hl : l.depth ≤ h := by
              simp only [CGTree.depth] at hd
              omega
            have hr : r.depth ≤ h := by
              simp only [CGTree.depth] at hd
              omega
            rw [cgTrees_succ h, Finset.mem_union]
            exact Or.inr (Finset.mem_image.mpr
              ⟨⟨l, r⟩, Finset.mem_product.mpr ⟨(ih l).mpr hl,
                (ih r).mpr hr⟩, rfl⟩)

/-- **Binary tree weights are nonnegative.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. If $p \ge 0$ and $q \ge 0$, then every one-nonterminal tree has nonnegative weight. -/
theorem cgWeight_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (t : CGTree) :
    0 ≤ t.weight p q := by
  induction t with
  | leaf =>
      simp only [CGTree.weight]
      exact hq
  | node l r ihl ihr =>
      simp only [CGTree.weight]
      exact mul_nonneg (mul_nonneg hp ihl) ihr

/-- **Bounded-depth binary trees grow with the bound.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. For every $h$, every one-nonterminal tree of depth at most $h$ also has depth at most $h
+ 1$: the finite set of trees of depth at most $h$ is contained in the set for $h + 1$. -/
theorem cgTrees_mono_subset (h : ℕ) : cgTrees h ⊆ cgTrees (h + 1) := by
  intro t ht
  rw [mem_cgTrees_iff h t] at ht
  rw [mem_cgTrees_iff (h + 1) t]
  omega

/-- **The total tree weight grows with the depth bound.**
A one-nonterminal tree is either a leaf or a node with two subtrees; its weight for real numbers $p$
and $q$ is $q$ for a leaf and $p$ times the weights of the two subtrees for a node. Write $W_h$ for
the sum of the weights of all one-nonterminal trees of depth at most $h$. If $p \ge 0$ and
$q \ge 0$, then $W_h \le W_{h+1}$ for every $h$. -/
theorem cgTotal_mono (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ℕ) :
    cgTotal p q h ≤ cgTotal p q (h + 1) := by
  simp only [cgTotal]
  apply Finset.sum_le_sum_of_subset_of_nonneg (cgTrees_mono_subset h)
  intro t _ _
  exact cgWeight_nonneg p q hp hq t

/-- **Recurrence for the total weight of bounded-depth binary trees.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. Let $T_h$ be the total weight of the one-nonterminal trees of depth at most $h$. For all
reals $p, q$ and every $h$, $T_{h+1} = q + p\,T_h^2$. -/
theorem cgTotal_succ (p q : ℝ) (h : ℕ) :
    cgTotal p q (h + 1) = q + p * (cgTotal p q h) ^ 2 := by
  have hdisj : Disjoint ({CGTree.leaf} : Finset CGTree)
      (((cgTrees h) ×ˢ (cgTrees h)).image
        (fun p => CGTree.node p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_singleton] at ht1
    rw [Finset.mem_image] at ht2
    obtain ⟨⟨l, r⟩, -, hEq⟩ := ht2
    subst ht1
    have hEq2 : CGTree.node l r = CGTree.leaf := hEq
    cases hEq2
  have hnode_inj : Function.Injective2 CGTree.node := by
    intro _ _ _ _ h
    cases h
    exact ⟨rfl, rfl⟩
  rw [cgTotal, cgTrees_succ h, Finset.sum_union hdisj]
  simp only [Finset.sum_singleton, CGTree.weight]
  congr 1
  rw [sum_image_node_mul CGTree.node hnode_inj (CGTree.weight p q) p (fun _ _ => rfl)
    (cgTrees h) (cgTrees h)]
  simp only [cgTotal]
  ring

/-- **The Chi–Geman total-weight sequence.**
For real numbers $p$ and $q$, the Chi\u2013Geman sequence is defined by $S_0 = S_1 = 0$ and
$S_{n+2} = q + p\, S_{n+1}^2$. -/
def chiGemanS (p q : ℝ) : ℕ → ℝ
  | 0 => 0
  | (n + 1) => if n = 0 then 0 else q + p * (chiGemanS p q n) ^ 2

/-- **The Chi–Geman sequence starts at zero.**
For real numbers $p$ and $q$, the Chi\u2013Geman sequence ($S_0 = S_1 = 0$,
$S_{n+2} = q + p\, S_{n+1}^2$) satisfies $S_0 = 0$. -/
theorem chiGemanS_zero (p q : ℝ) : chiGemanS p q 0 = 0 := rfl

/-- **The first cutoff sums vanish.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For all reals $p, q$, $S_1 = 0$: no tree has depth at most $0$, since leaves have
depth $1$. -/
theorem chiGemanS_one (p q : ℝ) : chiGemanS p q 1 = 0 := rfl

/-- **Recurrence of the Chi–Geman sequence.**
For real numbers $p$ and $q$ and every natural number $n$, the Chi\u2013Geman sequence satisfies
$S_{n+2} = q + p\, S_{n+1}^2$. -/
theorem chiGemanS_succ_succ (p q : ℝ) (n : ℕ) :
    chiGemanS p q (n + 1 + 1) =
      q + p * (chiGemanS p q (n + 1)) ^ 2 := rfl

/-- **Cutoff sums are total weights of bounded-depth trees.**
A one-nonterminal tree is a finite binary tree: either a leaf or a node with a left and a right
subtree. Its depth is $1$ for a leaf and one more than the larger depth of the subtrees for a node.
For reals $p$ and $q$, its weight is $q$ for a leaf and $p$ times the weights of the two subtrees
for a node. Define $S_0 = S_1 = 0$ and $S_{h+1} = q + p\,S_h^2$ for $h \ge 1$. For all reals $p, q$
and every $h$, $S_{h+1}$ equals the total weight of the trees of depth at most $h$. -/
theorem chiGemanS_link (p q : ℝ) (h : ℕ) :
    chiGemanS p q (h + 1) = cgTotal p q h := by
  induction h with
  | zero =>
      rw [chiGemanS_one, cgTotal, cgTrees_zero, Finset.sum_empty]
  | succ h ih =>
      rw [chiGemanS_succ_succ p q h, cgTotal_succ p q h, ih]

/-- **The Chi–Geman sequence is nonnegative.**
For real numbers $p$ and $q$, the Chi\u2013Geman sequence is defined by $S_0 = S_1 = 0$ and
$S_{n+2} = q + p\, S_{n+1}^2$. If $p \ge 0$ and $q \ge 0$, then $S_h \ge 0$ for every $h$. -/
theorem chiGemanS_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ℕ) :
    0 ≤ chiGemanS p q h := by
  have pair : ∀ n, 0 ≤ chiGemanS p q n ∧ 0 ≤ chiGemanS p q (n + 1) := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_⟩
        · simp only [chiGemanS_zero p q, le_refl]
        · simp only [chiGemanS_one p q, le_refl]
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [chiGemanS_succ_succ p q n]
        have hsq : 0 ≤ (chiGemanS p q (n + 1)) ^ 2 := by
          rw [pow_two]
          exact mul_self_nonneg _
        exact add_nonneg hq (mul_nonneg hp hsq)
  exact (pair h).1

/-- **Post-fixed points bound the Chi–Geman sequence.**
For real numbers $p$ and $q$, the Chi\u2013Geman sequence is defined by $S_0 = S_1 = 0$ and
$S_{n+2} = q + p\, S_{n+1}^2$. Let $p \ge 0$ and $q \ge 0$, and let $b$ be a real number with
$q + p\, b^2 \le b$. Then $S_h \le b$ for every $h$. -/
theorem chiGemanS_le_bound (p q b : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : q + p * b ^ 2 ≤ b) (h : ℕ) : chiGemanS p q h ≤ b := by
  have hnn : ∀ m, 0 ≤ chiGemanS p q m := chiGemanS_nonneg p q hp hq
  have hb0 : 0 ≤ b :=
    le_trans (add_nonneg hq (mul_nonneg hp (by
      rw [pow_two]
      exact mul_self_nonneg _))) hb
  have pair : ∀ n, chiGemanS p q n ≤ b ∧ chiGemanS p q (n + 1) ≤ b := by
    intro n
    induction n with
    | zero =>
        change chiGemanS p q 0 ≤ b ∧ chiGemanS p q 1 ≤ b
        simp only [chiGemanS_zero p q, chiGemanS_one p q]
        exact ⟨hb0, hb0⟩
    | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [chiGemanS_succ_succ p q n]
        have hsq : (chiGemanS p q (n + 1)) ^ 2 ≤ b ^ 2 := by
          have h1 : 0 ≤ chiGemanS p q (n + 1) := hnn _
          have hfac : b ^ 2 - (chiGemanS p q (n + 1)) ^ 2 =
              (b - chiGemanS p q (n + 1)) *
                (b + chiGemanS p q (n + 1)) := by ring
          have hpos : 0 ≤ (b - chiGemanS p q (n + 1)) *
              (b + chiGemanS p q (n + 1)) :=
            mul_nonneg (sub_nonneg.mpr ih.2) (by linarith)
          linarith
        calc q + p * (chiGemanS p q (n + 1)) ^ 2
            ≤ q + p * b ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hsq hp
              linarith
          _ ≤ b := hb
  exact (pair h).1

/-- **The Chi–Geman sequence is nondecreasing.**
For real numbers $p$ and $q$, the Chi\u2013Geman sequence is defined by $S_0 = S_1 = 0$ and
$S_{n+2} = q + p\, S_{n+1}^2$. If $p \ge 0$ and $q \ge 0$, then $S_n \le S_{n+1}$ for every $n$. -/
theorem chiGemanS_mono (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    chiGemanS p q n ≤ chiGemanS p q (n + 1) := by
  cases n with
  | zero =>
      change chiGemanS p q 0 ≤ chiGemanS p q 1
      rw [chiGemanS_zero, chiGemanS_one]
  | succ n =>
      rw [chiGemanS_link p q (n + 1), chiGemanS_link p q n]
      exact cgTotal_mono p q hp hq n

/-- The cutoff sums converge to their supremum `L`, a fixed point of
`x ↦ q + p * x ^ 2` that lies below every post-fixed point `b`. -/
private theorem exists_tendsto_chiGemanS_fixedPoint (p q b : ℝ) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hb : q + p * b ^ 2 ≤ b) :
    ∃ L, L ≤ b ∧ L = q + p * L ^ 2 ∧ Tendsto (chiGemanS p q) atTop (𝓝 L) := by
  have hmono : Monotone (chiGemanS p q) :=
    monotone_nat_of_le_succ (chiGemanS_mono p q hp hq)
  have hbdd : BddAbove (Set.range (chiGemanS p q)) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact chiGemanS_le_bound p q b hp hq hb n
  have hT : Tendsto (chiGemanS p q) atTop (𝓝 (⨆ n, chiGemanS p q n)) :=
    tendsto_atTop_ciSup hmono hbdd
  refine ⟨⨆ n, chiGemanS p q n,
    ciSup_le fun n => chiGemanS_le_bound p q b hp hq hb n, ?_, hT⟩
  have h1 : Tendsto (fun n => chiGemanS p q (n + 1)) atTop
      (𝓝 (⨆ n, chiGemanS p q n)) := (tendsto_add_atTop_iff_nat 1).2 hT
  have h2 : Tendsto (fun n => chiGemanS p q (n + 1 + 1)) atTop
      (𝓝 (⨆ n, chiGemanS p q n)) := (tendsto_add_atTop_iff_nat 1).2 h1
  have h3 : Tendsto (fun n => q + p * chiGemanS p q (n + 1) ^ 2) atTop
      (𝓝 (q + p * (⨆ n, chiGemanS p q n) ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (h1.pow 2))
  have heq : (fun n => chiGemanS p q (n + 1 + 1)) =
      fun n => q + p * chiGemanS p q (n + 1) ^ 2 :=
    funext fun n => chiGemanS_succ_succ p q n
  rw [heq] at h2
  exact tendsto_nhds_unique h2 h3

/-- **The Chi and Geman bound: cutoff sums stay at most one half.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = 2/3$ and $q = 1/3$, every cutoff sum satisfies $S_h \le 1/2$, because
$\tfrac13 + \tfrac23 \cdot (\tfrac12)^2 = \tfrac12$. So although these weights are normalized, the
trees of any bounded depth carry total weight at most $1/2$ (Chi and Geman, 1998). -/
theorem chiGeman_main_half (h : ℕ) :
    chiGemanS (2 / 3) (1 / 3) h ≤ 1 / 2 := by
  apply chiGemanS_le_bound _ _ _ (by norm_num) (by norm_num) ?_ h
  norm_num

/-- **Missing mass in the Chi-Geman example.**
Let $S_0 = S_1 = 0$ and $S_{n+1} = \tfrac13 + \tfrac23 S_n^2$ for $n \ge 1$, so $S_2 = 1/3$. With
this index shift, $S_{h+1}$ is the total weight captured at cutoff $h$, the summed weight of the
Chi-Geman derivation trees of depth at most $h$. Then $1 - S_h \ge 1/2$ for every $h \in \mathbb N$.
-/
theorem chiGeman_missing_mass (h : ℕ) :
    1 / 2 ≤ 1 - chiGemanS (2 / 3) (1 / 3) h := by
  have hle := chiGeman_main_half h
  linarith

/-- **Cutoff sums for p = 1/2 stay at most one.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = q = 1/2$, every cutoff sum satisfies $S_h \le 1$. This is only an upper
bound; the cutoff sums in fact tend to $1$. -/
theorem chiGemanS_half_le_one (h : ℕ) :
    chiGemanS (1 / 2) (1 / 2) h ≤ 1 := by
  apply chiGemanS_le_bound _ _ _ (by norm_num) (by norm_num) ?_ h
  norm_num

/-- **Cutoff sums for p = 1/3 stay at most one.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = 1/3$ and $q = 2/3$, every cutoff sum satisfies $S_h \le 1$. This is only an
upper bound; the cutoff sums in fact tend to $1$. -/
theorem chiGemanS_third_le_one (h : ℕ) :
    chiGemanS (1 / 3) (2 / 3) h ≤ 1 := by
  apply chiGemanS_le_bound _ _ _ (by norm_num) (by norm_num) ?_ h
  norm_num

/-- **The recurrence for p = 1/2 has the unique fixed point one.**
Every real $x$ with $x = \tfrac12 + \tfrac12 x^2$ is equal to $1$. -/
theorem chiGeman_unique_half (x : ℝ) (h : x = 1 / 2 + (1 / 2) * x ^ 2) :
    x = 1 := by
  have h2 : (x - 1) ^ 2 = 0 := by linarith [h]
  have h3 : x - 1 = 0 := by
    by_contra hne
    exact pow_ne_zero 2 hne h2
  linarith

/-- **Fixed points of the recurrence for p = 1/3.**
Every real $x$ with $x = \tfrac23 + \tfrac13 x^2$ is equal to $1$ or to $2$. -/
theorem chiGeman_fixed_third (x : ℝ) (h : x = 2 / 3 + (1 / 3) * x ^ 2) :
    x = 1 ∨ x = 2 := by
  have h2 : (x - 1) * (x - 2) = 0 := by linarith [h]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    linarith
  · right
    linarith

/-- **Cutoff sums for p = 1/2 tend to one.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = q = 1/2$, the sequence $S_h$ converges to $1$ as $h \to \infty$. -/
theorem tendsto_chiGemanS_half :
    Tendsto (chiGemanS (1 / 2) (1 / 2)) atTop (𝓝 1) := by
  obtain ⟨L, -, hL, hT⟩ := exists_tendsto_chiGemanS_fixedPoint (1 / 2) (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num)
  rwa [chiGeman_unique_half L hL] at hT

/-- **Cutoff sums for p = 1/3 tend to one.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = 1/3$ and $q = 2/3$, the sequence $S_h$ converges to $1$ as $h \to \infty$;
$1$ is the smaller of the two fixed points $1$ and $2$ of $x \mapsto \tfrac23 + \tfrac13 x^2$. -/
theorem tendsto_chiGemanS_third :
    Tendsto (chiGemanS (1 / 3) (2 / 3)) atTop (𝓝 1) := by
  obtain ⟨L, hL1, hL, hT⟩ := exists_tendsto_chiGemanS_fixedPoint (1 / 3) (2 / 3) 1
    (by norm_num) (by norm_num) (by norm_num)
  rcases chiGeman_fixed_third L hL with h | h
  · rwa [h] at hT
  · linarith

/-- **The second cutoff sum for the Chi and Geman weights.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = 2/3$ and $q = 1/3$, $S_2 = q = 1/3$: the only tree of depth at most $1$ is
the leaf. -/
theorem chiGemanS_two : chiGemanS (2 / 3) (1 / 3) 2 = 1 / 3 := by
  change chiGemanS (2 / 3) (1 / 3) (0 + 1 + 1) = 1 / 3
  rw [chiGemanS_succ_succ, chiGemanS_one]
  norm_num

/-- **The third cutoff sum for the Chi and Geman weights.**
For reals $p, q$, the cutoff sums $S_h$ are defined by $S_0 = 0$, $S_1 = 0$ and $S_{h+1} = q +
p\,S_h^2$ for $h \ge 1$; by the index shift, $S_{h+1}$ is the total weight of the one-nonterminal
trees of depth at most $h$, where a leaf has weight $q$ and a node weight $p$ times the weights of
its subtrees. For $p = 2/3$ and $q = 1/3$, $S_3 = q + p\,q^2 = 11/27$. -/
theorem chiGemanS_three : chiGemanS (2 / 3) (1 / 3) 3 = 11 / 27 := by
  change chiGemanS (2 / 3) (1 / 3) (1 + 1 + 1) = 11 / 27
  rw [chiGemanS_succ_succ, show (1 + 1 : ℕ) = 2 from rfl, chiGemanS_two]
  norm_num

/-- **The Chi and Geman weights on the example grammar.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The Chi and Geman weight function gives weight $1/3$
to every rule whose right-hand side is a single terminal, so to $A \to a$, and weight $2/3$ to every
other rule, so to $A \to A\,A$. These weights are normalized. -/
noncomputable def cgWeightFun : ContextFreeRule Unit ambG.NT → ℝ
  | ⟨_, [Symbol.terminal _]⟩ => 1 / 3
  | _ => 2 / 3

/-- **Chi-Geman weights on the ambiguous grammar are normalized.**
On the grammar with one nonterminal $A$ and rules $A \to AA$ and $A \to a$, the weights $q(A \to AA)
= 2/3$ and $q(A \to a) = 1/3$ are nonnegative and sum to $1$ over the rules of $A$. -/
theorem cgWeightFun_normalized : IsNormalized Unit ambG cgWeightFun := by
  have hrules : ambG.rules =
      {⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩,
        ⟨(), [Symbol.terminal ()]⟩} := rfl
  constructor
  · intro r hr
    rw [hrules, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · have e1 : cgWeightFun
          ⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩ =
          2 / 3 := rfl
      rw [e1]
      norm_num
    · have e2 : cgWeightFun ⟨(), [Symbol.terminal ()]⟩ = 1 / 3 := rfl
      rw [e2]
      norm_num
  · intro A
    have hA : A = ambG.initial := by cases A; rfl
    rw [hA]
    have hF : ambG.rules.filter (fun r => r.input = ambG.initial) = ambG.rules := by
      decide
    rw [hF, hrules]
    have hne : (⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩ :
        ContextFreeRule Unit ambG.NT) ≠
        ⟨(), [Symbol.terminal ()]⟩ := by decide
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    have e1 : cgWeightFun
        ⟨(), [Symbol.nonterminal (), Symbol.nonterminal ()]⟩ = 2 / 3 := rfl
    have e2 : cgWeightFun ⟨(), [Symbol.terminal ()]⟩ = 1 / 3 := rfl
    rw [e1, e2]
    norm_num

/-! ## The Chi-Geman cutoff sums are the grammar's tree masses -/

/-- **The example grammar has a single nonterminal.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Every nonterminal of this grammar equals its start
symbol $A$. -/
theorem ambG_NT_eq_initial (A : ambG.NT) : A = ambG.initial := by
  cases A
  rfl

/-- The terminal rule `A -> a` of `ambG`. -/
private theorem ambG_terminal_mem :
    (⟨ambG.initial, [Symbol.terminal ()]⟩ : ContextFreeRule Unit ambG.NT) ∈ ambG.rules := by
  decide

/-- The binary rule `A -> A A` of `ambG`. -/
private theorem ambG_binary_mem :
    (⟨ambG.initial, [Symbol.nonterminal ambG.initial, Symbol.nonterminal ambG.initial]⟩ :
      ContextFreeRule Unit ambG.NT) ∈ ambG.rules := by
  decide

/-- **Every derivation tree of the example grammar is valid.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Every derivation tree whose labels are this grammar's
nonterminal and terminal is valid for the grammar: its only possible leaf rule $A \to a$ and its
only possible node rule $A \to A\,A$ are both rules of the grammar, and all roots are $A$. -/
theorem isValidTree_ambG (t : PDerivTree ambG.NT Unit) : IsValidTree Unit ambG t := by
  induction t with
  | leaf A a =>
      rw [ambG_NT_eq_initial A]
      cases a
      exact ambG_terminal_mem
  | node A B C l r ihl ihr =>
      rw [ambG_NT_eq_initial A, ambG_NT_eq_initial B, ambG_NT_eq_initial C]
      exact ⟨ambG_binary_mem, ambG_NT_eq_initial _, ambG_NT_eq_initial _, ihl, ihr⟩

/-- **Shape of an example derivation tree.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The shape of a derivation tree of this grammar is the
one-nonterminal binary tree obtained recursively: a leaf becomes a leaf, and a node becomes a node
whose subtrees are the shapes of its subtrees; the labels are forgotten. -/
def toCGTree : PDerivTree ambG.NT Unit → CGTree
  | .leaf _ _ => .leaf
  | .node _ _ _ l r => .node (toCGTree l) (toCGTree r)

/-- **The example derivation tree with a given shape.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. A one-nonterminal binary tree is turned into a
derivation tree of this grammar recursively: a leaf becomes the leaf for $A \to a$, and a node with
subtrees $l$ and $r$ becomes the node for $A \to A\,A$ whose subtrees are the derivation trees for
$l$ and $r$. -/
def ofCGTree : CGTree → PDerivTree ambG.NT Unit
  | .leaf => .leaf ambG.initial ()
  | .node l r => .node ambG.initial ambG.initial ambG.initial (ofCGTree l) (ofCGTree r)

/-- **Shape of the example tree of a binary tree.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Turning a one-nonterminal binary tree into the
derivation tree of this grammar of the same shape, and then taking the shape of that derivation
tree, gives back the original binary tree. -/
theorem toCGTree_ofCGTree (t : CGTree) : toCGTree (ofCGTree t) = t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr => exact congrArg₂ CGTree.node ihl ihr

/-- **Shapes and example derivation trees are in bijection.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Turning a derivation tree of this grammar into its
shape as a one-nonterminal binary tree and then back into a derivation tree gives the original tree.
Together with the converse identity, the two maps are inverse bijections. -/
theorem ofCGTree_toCGTree (t : PDerivTree ambG.NT Unit) : ofCGTree (toCGTree t) = t := by
  induction t with
  | leaf A a =>
      rw [ambG_NT_eq_initial A]
      rfl
  | node A B C l r ihl ihr =>
      rw [ambG_NT_eq_initial A, ambG_NT_eq_initial B, ambG_NT_eq_initial C]
      exact congrArg₂ (PDerivTree.node ambG.initial ambG.initial ambG.initial) ihl ihr

/-- **One-nonterminal trees embed injectively as derivation trees.**
Map each one-nonterminal binary tree to the derivation tree of the grammar $A \to A A$, $A \to a$
with the same shape: a leaf goes to the leaf $A \to a$, and a node with subtrees $l$ and $r$ goes to
an application of $A \to A A$ to the images of $l$ and $r$. This map is injective. -/
theorem ofCGTree_injective : Function.Injective ofCGTree :=
  Function.LeftInverse.injective toCGTree_ofCGTree

/-- **Turning a binary tree into an example derivation tree preserves depth.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. Every one-nonterminal binary tree becomes a derivation
tree of this grammar of the same shape, with leaves $A \to a$ and nodes $A \to A\,A$. Depths of both
kinds of tree are $1$ for a leaf and one more than the larger subtree depth for a node. For every
binary tree, the depth of the corresponding derivation tree equals its own depth. -/
theorem depthOf_ofCGTree (t : CGTree) : (ofCGTree t).depthOf = t.depth := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
      simp only [ofCGTree, PDerivTree.depthOf, CGTree.depth, ihl, ihr]

/-- **Example derivation trees carry the binary tree weight.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. For a real weight $q(r)$ on each rule $r$, the weight
of a leaf $A \to a$ is $q(A \to a)$, and the weight of a node is $q(A \to B\,C)$ times the weights
of its two subtrees. Let the rule weights give $p$ to $A \to A\,A$ and $q$ to $A \to a$. For every
one-nonterminal binary tree, the weight of the derivation tree of the same shape equals the binary
tree's weight, which is $q$ for a leaf and $p$ times the weights of the two subtrees for a node. -/
theorem weightOf_ofCGTree (w : ContextFreeRule Unit ambG.NT → ℝ) (p q : ℝ)
    (hp : w ⟨ambG.initial, [Symbol.nonterminal ambG.initial,
      Symbol.nonterminal ambG.initial]⟩ = p)
    (hq : w ⟨ambG.initial, [Symbol.terminal ()]⟩ = q) (t : CGTree) :
    (ofCGTree t).weightOf w = t.weight p q := by
  induction t with
  | leaf => exact hq
  | node l r ihl ihr =>
      simp only [ofCGTree, PDerivTree.weightOf, CGTree.weight, hp, ihl, ihr]

/-- **Bounded-depth trees of the example grammar.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The depth of a leaf is $1$, and the depth of a node is
one more than the larger depth of its subtrees. For a natural number $h$, the bounded set of example
trees is the finite set of all valid derivation trees of the grammar of depth at most $h$, of any
yield. It is obtained by turning each one-nonterminal binary tree of depth at most $h$ into the
derivation tree of the same shape. -/
def ambTreesUpTo (h : ℕ) : Finset (PDerivTree ambG.NT Unit) :=
  (cgTrees h).map ⟨ofCGTree, ofCGTree_injective⟩

/-- **Membership in the bounded example trees.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The depth of a leaf is $1$, and the depth of a node is
one more than the larger depth of its subtrees. A derivation tree belongs to the bounded set of
example trees for $h$ if and only if it is valid for the grammar and its depth is at most $h$. -/
theorem mem_ambTreesUpTo_iff (h : ℕ) (t : PDerivTree ambG.NT Unit) :
    t ∈ ambTreesUpTo h ↔ IsValidTree Unit ambG t ∧ t.depthOf ≤ h := by
  constructor
  · intro ht
    rw [ambTreesUpTo, Finset.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨isValidTree_ambG _, ?_⟩
    change (ofCGTree s).depthOf ≤ h
    rw [depthOf_ofCGTree]
    exact (mem_cgTrees_iff h s).1 hs
  · rintro ⟨-, hd⟩
    rw [ambTreesUpTo, Finset.mem_map]
    refine ⟨toCGTree t, (mem_cgTrees_iff h _).2 ?_, ofCGTree_toCGTree t⟩
    rw [← depthOf_ofCGTree, ofCGTree_toCGTree]
    exact hd

/-- **Cutoff sums are the total weights of bounded example trees.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The depth of a leaf is $1$, and the depth of a node is
one more than the larger depth of its subtrees. Let real rule weights give $p$ to $A \to A\,A$ and
$q$ to $A \to a$, and define $S_0 = S_1 = 0$ and $S_{h+1} = q + p\,S_h^2$ for $h \ge 1$. For every
$h$, the valid derivation trees of the grammar of depth at most $h$ have total weight $S_{h+1}$. -/
theorem sum_ambTreesUpTo_weightOf (w : ContextFreeRule Unit ambG.NT → ℝ) (p q : ℝ)
    (hp : w ⟨ambG.initial, [Symbol.nonterminal ambG.initial,
      Symbol.nonterminal ambG.initial]⟩ = p)
    (hq : w ⟨ambG.initial, [Symbol.terminal ()]⟩ = q) (h : ℕ) :
    ∑ t ∈ ambTreesUpTo h, t.weightOf w = chiGemanS p q (h + 1) := by
  rw [ambTreesUpTo, Finset.sum_map, chiGemanS_link, cgTotal]
  exact Finset.sum_congr rfl fun t _ => weightOf_ofCGTree w p q hp hq t

/-- **The Chi and Geman bound for the normalized example grammar.**
The ambiguous example grammar has one nonterminal $A$, which is its start symbol, one terminal $a$,
and the two rules $A \to A\,A$ and $A \to a$. The depth of a leaf is $1$, and the depth of a node is
one more than the larger depth of its subtrees. Give $A \to a$ the weight $1/3$ and $A \to A\,A$ the
weight $2/3$; these weights are normalized. Then for every $h$, the valid derivation trees of the
grammar of depth at most $h$ have total weight at most $1/2$. -/
theorem sum_ambTreesUpTo_cgWeightFun_le_half (h : ℕ) :
    ∑ t ∈ ambTreesUpTo h, t.weightOf cgWeightFun ≤ 1 / 2 := by
  rw [sum_ambTreesUpTo_weightOf cgWeightFun (2 / 3) (1 / 3) rfl rfl h]
  exact chiGeman_main_half (h + 1)

end Cslib.Language
