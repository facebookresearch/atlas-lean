# Functional equation of a simple variety of plane trees

Let $\boldsymbol a$ and $\phi_{\boldsymbol a}$ be as in the simple variety of plane trees, and let $t_n$ be the number of $\boldsymbol a$-typed plane trees with $n$ vertices. The counting series $T(z)=\sum_{n\ge1}t_nz^n\in\mathbb Q[[z]]$ has zero constant term and satisfies

$$T(z)=z\,\phi_{\boldsymbol a}\big(T(z)\big),$$

where $\phi_{\boldsymbol a}(T(z))=\sum_{j\ge0}a_j\,T(z)^j$ is a formal substitution, convergent coefficient by coefficient because $T(z)^j$ has no terms of degree below $j$. Moreover $T$ is the only series with zero constant term that satisfies this equation.

## Depends on

- [Simple variety of plane trees](typed-plane-tree.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Proof depends on

- [Root decomposition of typed plane trees](plane-tree-root-decomposition.md)
- [Counting series of fixed-length sequences](fixed-length-sequence-ogf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.1, Proposition I.5 and its proof, with the extension to several node types of one outdegree, p. 66](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.6, Theorem A.2, uniqueness for the formal equation, p. 732](https://ac.cs.princeton.edu/home/AC.pdf).
