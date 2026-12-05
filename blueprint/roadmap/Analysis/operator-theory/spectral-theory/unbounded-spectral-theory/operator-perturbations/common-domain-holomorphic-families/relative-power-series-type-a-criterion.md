# A relatively bounded operator power series gives a type (A) family

Let E be complex Banach, D⊂E linear, A:D→E closed, and B_n:D→E linear for n≥1 with ||B_nx||≤c^(n-1)(b||x||+a||Ax||), a,b,c≥0. Then A(z)=A+sum_(n≥1)z^nB_n is closed with domain D and type (A) for |z|(a+c)<1. If a+c=0 the radius is unrestricted. The perturbation bound is |z|/(1-c|z|)(b||x||+a||Ax||).

## Proof sketch

The geometric estimate gives uniform graph-norm convergence and the displayed bound. Its A-relative coefficient a|z|/(1-c|z|) is <1, so the perturbed graph norm is equivalent to A’s and remains complete; hence A(z) is closed. On every smaller disk both the coefficient series and its termwise derivative converge uniformly in graph-operator norm by the geometric and n-weighted geometric bounds. The difference-quotient estimate therefore proves norm holomorphy directly, giving type (A). The zero constants give the exact finite/constant cases.

## Depends on

- [The graph-norm domain of a linear operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-operator-graph-norm.md)
- [Common-domain holomorphic families of type (A)](holomorphic-family-type-a.md)

## Proof depends on

- [A closed operator has a complete graph-norm domain](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/closed-operator-graph-domain-complete.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VII Theorem 2.6, equations (2.5)–(2.9) and full proof, pp. 377–378.
