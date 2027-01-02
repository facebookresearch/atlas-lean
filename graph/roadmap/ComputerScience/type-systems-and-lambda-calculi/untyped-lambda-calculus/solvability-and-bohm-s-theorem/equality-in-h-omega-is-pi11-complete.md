# Equality in the λ-theory Hω is Π¹₁-complete

Fix a Gödel coding of untyped λ-terms with decidable syntax and computable syntactic operations. Write $\ulcorner M\urcorner$ for the code of a term $M$, and fix a computable pairing bijection $\langle\cdot,\cdot\rangle:\mathbb N^2\to\mathbb N$. Write $=_\omega$ for equality of closed terms in $\mathcal H\omega$, the theory obtained by extending β-conversion to identify all closed unsolvable terms and closing under the ω-rule.

**Theorem.** The set

$$
E_\omega=\{\langle\ulcorner M\urcorner,\ulcorner N\urcorner\rangle : M,N\text{ are closed untyped λ-terms and }M=_\omega N\}
$$

is $\Pi^1_1$-complete under computable many-one reductions. This resolves Barendregt's Conjecture 17.4.15.

## Depends on

- [Closed-term equality in the λ-theory Hω](closed-term-equality-in-h-omega.md)
- [Π¹₁ predicates and computable many-one completeness](pi11-completeness.md)

## Proof depends on

- [Solvable terms are those with a head normal form](solvability-head-normal-forms-and-head-reduction.md)
- [Well-foundedness of recursive trees is Π¹₁-complete](well-founded-recursive-trees-are-pi11-complete.md)
- [Barendregt's encoding of subtree well-foundedness into Hω](barendregt-tree-encoding-in-h-omega.md)

## Proof sketch

For the upper bound, quantify universally over sets of codes of pairs of closed terms. Require that every set containing the axioms and closed under the defining rules contain the pair in question. This expresses membership in the least such relation. The axiom and closure conditions are arithmetical in the set: the ω-rule ranges over natural-number codes of closed arguments, and unsolvability is arithmetical because solvability is equivalent to reduction to a head normal form by a finite sequence of β-steps. The initial check that the input codes a pair of closed terms is also arithmetical.

For hardness, let $P(n)$ be any $\Pi^1_1$ predicate of a natural number $n$. The finite-prefix normal form gives a uniformly recursive family of trees $T_n$ with $P(n)$ equivalent to well-foundedness of $T_n$. The encoding gives closed terms $B_{0,n}$ and $B_{1,n}$ effectively from $n$. With $e$ the Church numeral for the code of the empty sequence, $B_{0,n}e=_\omega B_{1,n}e$ holds exactly when $T_n$ is well founded, including when the tree is empty. Sending $n$ to the paired codes of these two applied terms is the required computable many-one reduction.

## Sources

- Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006), <https://doi.org/10.2168/LMCS-2(4:5)2006>. Abstract and Section 1 for the claim and conjecture; Definition 2.1 for the inference system; Theorems 8.1, 8.5 and 8.6 and Corollary 8.7 for the reduction. Numbering follows the [arXiv v2 PDF](https://arxiv.org/pdf/cs/0609080v2).
