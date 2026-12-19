# Well-founded trees and Hω equality

Intrigila and Statman proved Barendregt’s Conjecture 17.4.15: the provable equations between closed
terms of $\mathcal H\omega$ form a $\Pi^1_1$-complete set. The theory starts with β-conversion, identifies
all closed unsolvable terms, and admits the ω-rule for **all** closed arguments. This is not the pure
λβ-calculus with the ω-rule: for that different theory, the authors’ introduction recalls their reduction
from true $\Pi^0_2$ sentences and their nonarithmeticality result.

**Upper bound.** A closed equation is provable exactly when its code belongs to every relation $R$ on
closed terms that contains the axioms and is closed under the rules. These conditions are arithmetical
relative to $R$: the ω-rule ranges over natural-number codes of closed arguments, and unsolvability
can be expressed by the absence of a finite head reduction to head normal form. Thus membership in
$\mathcal H\omega$ has one universal set quantifier, over $R$, followed by an arithmetical formula.
This gives the $\Pi^1_1$ upper bound.

**Hardness.** The proof of Corollary 8.7 gives the reduction in the other direction. For a
$\Pi^1_1$ predicate $P$ and input $n$, the unsecured tree $T_n$ records the sequences with no
proper initial segment that passes its recursive test. An infinite branch of $T_n$
is a witness against $P(n)$. From $T_n$ one constructs two terms with different passive numeral
parameters. At the code of the empty sequence their equality decides whether the tree is well founded.

The two implications have different proofs. Well-founded induction propagates equality from the children
of a sequence to that sequence. Conversely, a proof of equality can be put in cascaded form; induction
on its ordinal controls what can be recovered at the children. The Böhm trees compared in this argument
are those of the continuation terms $\lambda z.B_i(\underline s*z)$, not simply the trees of the two
terms at the root.

## The theory and the complexity class

- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [η-conversion for closed terms in Hω](eta-for-closed-terms.md)
- [Π¹₁-completeness under many-one reductions](pi11-many-one-completeness.md)
- [Well-founded recursive trees of finite sequences](recursive-trees.md)
- [Representing a Π¹₁ predicate by its unsecured trees](unsecured-tree-representation.md)
- [Indices of well-founded recursive trees are Π¹₁-complete](well-founded-tree-indices.md)

## From a tree to two terms

- [Weak βΩ-reduction](weak-beta-omega-reduction.md)
- [A λ-term testing membership in an unsecured tree](tree-membership-term.md)
- [A tree test that retains its numeral parameter](head-sensitive-tree-test.md)
- [The λ-term that tests a tail of Church numerals](numeral-tail-term.md)
- [Equality on a tail of the Church numerals](equality-on-numeral-tails.md)
- [The two closed terms representing an unsecured tree](barendregt-terms.md)
- [Unfolding the two terms at a sequence](unfolding-at-a-sequence.md)

## The proof machinery for the converse

- [Normal endpieces of Hω proofs](normal-endpieces.md)
- [Ordinal of an Hω proof](proof-ordinal.md)
- [Cascaded Hω proofs](cascaded-proofs.md)
- [Possibly infinite η-expansion of Böhm trees](eta-expansion-of-bohm-trees.md)
- [Hω equality preserves Böhm trees up to η](bohm-tree-invariant.md)
- [Every Hω equation has a cascaded proof](existence-of-cascaded-proofs.md)
- [Recovering closed arguments from a cascaded proof](recovery-of-closed-arguments.md)

## The reduction

- [Well-founded subtrees give equal λ-terms](well-foundedness-implies-equality.md)
- [Equality of the constructed terms forces well-foundedness](equality-implies-well-foundedness.md)
- [The provable equations of Hω are Π¹₁-complete](provable-equations-are-pi11-complete.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), introduction and §§2–8.
- W. Dean and A. Naibo, [“Recursive Functions”](https://plato.stanford.edu/archives/fall2024/entries/recursive-functions/), *Stanford Encyclopedia of Philosophy*, Fall 2024, §§3.5–3.6.
- B. Intrigila, G. Manzonetto and A. Polonsky, “Degrees of Extensionality in the Theory of Böhm Trees and Sallé’s Conjecture”, *Logical Methods in Computer Science* 15(1:6) (2019), [published text (arXiv:1802.07320v3)](https://arxiv.org/pdf/1802.07320v3), §§1–2.
