# The two coefficient boxes for counting Eisenstein polynomials

Fix integers $d\ge2$ and $H\ge1$. For $f(X)=a_dX^d+\cdots+a_0\in\mathbb Z[X]$ of degree $d$, a prime $p$ is an Eisenstein witness if $p\nmid a_d$, $p\mid a_i$ for $0\le i<d$, and $p^2\nmid a_0$. Count polynomials having at least one such witness in each of the following boxes:

- $E_d(H)$ counts the monic ones: $a_d=1$ and $|a_i|\le H$ for $0\le i<d$.
- $F_d(H)$ counts those with $|a_i|\le H$ for all $0\le i\le d$, with $a_d\ne0$ but not required to equal $1$.

These are counts of polynomials, not counts of witnesses. In particular the second box includes the monic polynomials.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [A height box with prescribed leading coefficients](height-box-with-prescribed-leading-coefficients.md)
- [The prime witness set of an integer polynomial](prime-witness-set-of-an-integer-polynomial.md)

## Proof depends on

None; this is a definition.

## Expansion

Check against §1 of Heyman and Shparlinski that the two counts are the sizes of
$\{f\in\mathcal B_d(H;T):W(f)\ne\varnothing\}$ with $T=\{1\}$ and
$T=I_H\setminus\{0\}$ respectively. Verify that the filter is the same in both cases.

## Related results

- [Partitioning a height box by the least witness](partitioning-a-height-box-by-the-least-witness.md): assigning each qualifying polynomial to one prime gives a disjoint count.

## Sources

- R. Heyman and I. E. Shparlinski, [*On the Number of Eisenstein Polynomials of Bounded Height*](https://arxiv.org/pdf/1302.6094v1), Appl. Algebra Engrg. Comm. Comput. 24 (2013), 149–156; locators in arXiv:1302.6094v1, §1, equation (1), conditions (i)–(iii) and the definitions preceding Theorems 1 and 2, pp. 1–2.
