/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Basic
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction

/-!
# Quantified constraint satisfaction QCSP(Γ) over a finite constraint language

A finite constraint language `Γ`, a finite set of relations of positive arities on a finite
nonempty set `D`, is a well-formed template `A : FinRelStruct` of `MetaMathlibExt.Complexity.CSP`
(`TemplateWellFormed A`), with domain `D = {0, …, A.2.1 - 1}`. An instance of `QCSP(A)` is a
sentence `Q₀ x₀ Q₁ x₁ ⋯ Qₙ₋₁ xₙ₋₁ φ` in which every `Qᵢ` is `∀` or `∃` and `φ` is a conjunction
of atoms `R(x_{v₁}, …, x_{vᵣ})`, each `R` a relation of `A`. It is given by the list of its
quantifiers and by `φ` written as a structure `X` over the signature of `A`, as the inputs of
`cspDec` are: the elements `0, …, n - 1` of `X` are the variables and the tuples of `X` are the
atoms. The question is whether the sentence is true in `A` (`EvalQCSP`, `qcspDec`).

`addIsolatedElement A` is `Γ + 1`, the template `A` with one more domain element; when `A` is well
formed, so is `addIsolatedElement A`, and the new element appears in no relation.
`boolean3ClauseTemplate` is the template of the Boolean 3-clause relations, the eight ternary
relations `{0, 1}³ \ {t}` for `t ∈ {0, 1}³`.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, and §3, p. 10).
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.QCSP

open MetaMathlibExt.Complexity.CSP

/-- **Truth of a quantified conjunction of atoms.** Let $A$ be a template with domain
$D = \{0, \dots, |A| - 1\}$, where $|A|$ is the size of its domain, and let $X$ be a structure;
write $x_j$ for its element $j$, and read a tuple $(v_1, \dots, v_r)$ that $X$ lists for a symbol
$R$ as the atom $R(x_{v_1}, \dots, x_{v_r})$. For a list $(q_1, \dots, q_m)$ of quantifier flags
($\mathrm{true}$ for $\exists$, $\mathrm{false}$ for $\forall$), a natural number $i$ and an
assignment $f : \mathbb{N} \to \mathbb{N}$, the formula
$q_1 x_i \, q_2 x_{i+1} \cdots q_m x_{i+m-1} \bigwedge X$ holds under $f$ as follows, by
recursion on the list. For $m = 0$, it holds when $f$ is a homomorphism $X \to A$: $X$ and $A$
have the same signature, $f(x) \in D$ for every element $x$ of $X$, and for every symbol $R$ and
every tuple $(v_1, \dots, v_r)$ that $X$ lists for $R$, the tuple $(f(v_1), \dots, f(v_r))$ is
listed for $R$ in $A$. If $q_1 = \exists$, it holds when the formula
with prefix $(q_2, \dots, q_m)$ and first variable $x_{i+1}$ holds under $f[i \mapsto d]$ for
some $d \in D$; if $q_1 = \forall$, when it holds under $f[i \mapsto d]$ for every $d \in D$.
Here $f[i \mapsto d]$ agrees with $f$ except that it sends $i$ to $d$.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, for the sentences; §3, p. 10, for their prenex
form). The recursion is the usual truth condition of a prenex sentence. -/
def EvalQCSP (A X : FinRelStruct) : List Bool → ℕ → (ℕ → ℕ) → Prop
  | [], _, f => IsHom X A f
  | true :: pref, i, f => ∃ d < A.2.1, EvalQCSP A X pref (i + 1) (Function.update f i d)
  | false :: pref, i, f => ∀ d < A.2.1, EvalQCSP A X pref (i + 1) (Function.update f i d)

open Classical in
/-- **The quantified constraint satisfaction problem QCSP(A).** For a template $A = (\sigma, k, R)$
with domain $D = \{0, \dots, k - 1\}$, this is the decision problem accepting a bitstring $x$
exactly when $x$ decodes, under the canonical bitstring encoding, to a pair $(Q, X)$ of a list
$Q = (q_0, \dots, q_{n-1})$ of quantifier flags ($\mathrm{true}$ for $\exists$, $\mathrm{false}$
for $\forall$) and a structure $X = (\sigma', n', R')$ such that:

* $X$ is well formed: every arity of $\sigma'$ is at least $1$, $n' > 0$, $R'$ has one entry per
  symbol of $\sigma'$, and every tuple listed for a symbol has that symbol's arity and entries
  below $n'$;
* $X$ has the signature of $A$, $\sigma' = \sigma$, and exactly $n$ elements, $n' = n$;
* the sentence $q_0 x_0 \, q_1 x_1 \cdots q_{n-1} x_{n-1} \bigwedge X$ is true in $A$, with the
  quantifiers ranging over $D$, in the sense of the truth of a quantified conjunction of atoms
  above, with first variable $x_0$ and starting from the assignment that sends every variable
  to $0$.

The element $j$ of $X$ is the variable $x_j$, and a tuple $(v_1, \dots, v_r)$ that $X$ lists for
a symbol of $\sigma$ is an atom applying that symbol's relation in $A$ to
$(x_{v_1}, \dots, x_{v_r})$; so the sentence quantifies each of its variables once, in the order
$x_0, \dots, x_{n-1}$, and its atoms apply relations of $A$ to these variables. Bitstrings that
do not decode, or decode to a pair violating one of these conditions, are rejected. As in the
library's decision problem CSP(A), the structure $X$ has at least one element, so a sentence
with no variables is rejected.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, for the problem; §3, p. 10, for the prenex form of
instances). The encoding as bitstrings is this library's. -/
noncomputable def qcspDec (A : FinRelStruct) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x ↦
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := List Bool × FinRelStruct) x with
  | some (pref, X) => decide (StructWellFormed X ∧ X.1 = A.1 ∧ pref.length = X.2.1 ∧
      EvalQCSP A X pref 0 (fun _ ↦ 0))
  | none => false

/-- **Adding an isolated element, Γ + 1.** For a template $A = (\sigma, k, R)$ with domain
$\{0, \dots, k - 1\}$, this is the template $(\sigma, k + 1, R)$: the same signature and the same
lists of tuples, on the domain $\{0, \dots, k\}$ with the new element $k$.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1). -/
def addIsolatedElement (A : FinRelStruct) : FinRelStruct :=
  (A.1, A.2.1 + 1, A.2.2)

/-- **Γ + 1 is a template.** If $A$ is a well-formed template, then so is $A + 1$, the template
$A$ with one more domain element that no relation uses.

Source: derived here. -/
theorem templateWellFormed_addIsolatedElement {A : FinRelStruct} (hA : TemplateWellFormed A) :
    TemplateWellFormed (addIsolatedElement A) := by
  obtain ⟨hσ, -, hlen, htup⟩ := hA
  exact ⟨hσ, Nat.succ_pos _, hlen, fun s hs t ht ↦
    ⟨(htup s hs t ht).1, fun v hv ↦ Nat.lt_succ_of_lt ((htup s hs t ht).2 v hv)⟩⟩

/-- **The new element of Γ + 1 appears in no relation.** If $A = (\sigma, k, R)$ is a well-formed
template, then the element $k$ that $A + 1 = (\sigma, k + 1, R)$ adds to the domain is an entry
of no tuple listed for any symbol of $A + 1$.

Source: derived here. -/
theorem notMem_of_mem_addIsolatedElement {A : FinRelStruct} (hA : TemplateWellFormed A)
    {s : ℕ} {t : List ℕ} (ht : t ∈ (addIsolatedElement A).2.2.getD s []) : A.2.1 ∉ t := by
  obtain ⟨-, -, hlen, htup⟩ := hA
  change t ∈ A.2.2.getD s [] at ht
  by_cases hs : s < A.1.length
  · exact fun hmem ↦ lt_irrefl _ ((htup s hs t ht).2 _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)] at ht
    simp at ht

/-- **The Boolean 3-clause relations.** The template on the domain $\{0, 1\}$ with eight ternary
relation symbols $0, \dots, 7$, in which the relation of the symbol $k$ is
$\{0, 1\}^3 \setminus \{t_k\}$, where $t_0, \dots, t_7$ are the eight triples in $\{0, 1\}^3$ in
lexicographic order ($t_k$ lists the binary digits of $k$, most significant first). Reading $1$
as true and $0$ as false, the relation of the symbol $k$ is the set of assignments to
$(x_1, x_2, x_3)$ that satisfy the 3-clause $\ell_1 \lor \ell_2 \lor \ell_3$, where $\ell_j$ is
$x_j$ if the $j$-th entry of $t_k$ is $0$ and $\lnot x_j$ if it is $1$.

Source: D. Zhuk and B. Martin, *QCSP Monsters and the Demise of the Chen Conjecture*,
read as arXiv:1907.00239v4 (§1, p. 1, which names Quantified 3-Satisfiability; the listing
of the relations is this library's). -/
def boolean3ClauseTemplate : FinRelStruct :=
  let triples : List (List ℕ) :=
    [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]
  (List.replicate 8 3, 2, triples.map fun t ↦ triples.filter fun u ↦ u ≠ t)

/-- **The Boolean 3-clause relations form a template.** The template of the eight Boolean
3-clause relations on the domain $\{0, 1\}$ is well formed.

Source: derived here. -/
theorem templateWellFormed_boolean3ClauseTemplate :
    TemplateWellFormed boolean3ClauseTemplate := by
  unfold TemplateWellFormed StructWellFormed SigWellFormed boolean3ClauseTemplate
  decide

end MetaMathlibExt.Complexity.QCSP
