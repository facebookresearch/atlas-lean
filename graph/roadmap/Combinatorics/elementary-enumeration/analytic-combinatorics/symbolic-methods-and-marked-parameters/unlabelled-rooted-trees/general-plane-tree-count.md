# Number of general plane trees

Let $g_n$ count all unlabelled rooted plane trees with $n$ vertices, with no restriction on the number of children. Put $G(z)=\sum_{n\ge1}g_nz^n\in\mathbb Q[[z]]$. Then $G(z)=z\,(1-G(z))^{-1}$, equivalently $G(z)-G(z)^2=z$. For every $n\ge1$,

$$g_n=\frac1n\binom{2n-2}{n-1},$$

which is the Catalan number $C_{n-1}$, where $C_m=\frac1{m+1}\binom{2m}{m}$.

## Depends on

- [Rooted plane tree](../../../../../Biology/bioinformatics/rna-secondary-structure/rna-branching-polytope-and-parametric-folding/plane-tree.md)
- [Size of a rooted tree](../../../../../ComputerScience/data-structures/disjoint-sets-and-dynamic-trees/euler-tour-tree/size.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)

## Proof depends on

- [Simple variety of plane trees](typed-plane-tree.md)
- [Root decomposition of typed plane trees](plane-tree-root-decomposition.md)
- [Functional equation of a simple variety of plane trees](plane-simple-variety-equation.md)
- [Lagrange formula for simple varieties of plane trees](plane-simple-variety-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.2.3, the equation for general trees and its quadratic form, p. 34, and the Catalan count, p. 35](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.1, equations (66)–(67), p. 65, and the unrestricted characteristic in Proposition I.5 and its discussion, pp. 66–67](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`catalan` and `catalan_eq_centralBinom_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean#L52-L102), the Catalan numbers and $C_m=\binom{2m}{m}/(m+1)$.
