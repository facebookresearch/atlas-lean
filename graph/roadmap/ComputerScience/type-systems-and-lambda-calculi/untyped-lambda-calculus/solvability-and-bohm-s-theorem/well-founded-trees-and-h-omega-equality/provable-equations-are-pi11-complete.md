# The provable equations of Hω are Π¹₁-complete

Fix a standard effective coding of pairs of closed untyped λ-terms by natural numbers. Let $E$ be the
set of codes of pairs $(M,N)$ such that $M=_\omega N$ in $\mathcal H\omega$. Then $E$ is lightface
$\Pi^1_1$-complete under computable many-one reductions: $E$ belongs to $\Pi^1_1$, and for every $\Pi^1_1$
predicate $P$ on $\mathbb N$ there is a total computable map $g$ such that $P(n)$ if and only if $g(n)\in E$.

## Depends on

- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [Π¹₁-completeness under many-one reductions](pi11-many-one-completeness.md)

## Proof depends on

- [Representing a Π¹₁ predicate by its unsecured trees](unsecured-tree-representation.md)
- [Indices of well-founded recursive trees are Π¹₁-complete](well-founded-tree-indices.md)
- [The two closed terms representing an unsecured tree](barendregt-terms.md)
- [Well-founded subtrees give equal λ-terms](well-foundedness-implies-equality.md)
- [Equality of the constructed terms forces well-foundedness](equality-implies-well-foundedness.md)

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Corollary 8.7 and its proof, p. 17; uniformity in §8, p. 13.
