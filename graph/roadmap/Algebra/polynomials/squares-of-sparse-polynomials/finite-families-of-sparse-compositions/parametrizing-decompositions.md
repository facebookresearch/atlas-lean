# Term bounds and finite families for sparse polynomial compositions

Write $\tau(P)$ for the number of distinct monomials of $P$ with nonzero coefficient, including the constant monomial if it occurs.

**Theorem 1 (inner term bound).** There is a computable function $B:\mathbb N\to\mathbb N$ such that, for every pair of nonconstant polynomials $g,h\in\mathbb C[x]$ and every integer $\ell\ge 1$,

$$
\tau(g\circ h)\le\ell\quad\Longrightarrow\quad \tau(h)\le B(\ell).
$$

The same $B$ works for all $g$ and $h$, including inner polynomials of the form $ax^m+b$.

**Theorem 2 (finite families).** Fix an integer $\ell\ge1$. From $\ell$ one can compute integers $p,J$, equations for affine varieties $V_1,\ldots,V_J$ over $\mathbb Q$, and polynomial expressions as follows. Write $A_j=\mathbb Q[V_j]$ for the coordinate ring of $V_j$. The $j$-th family has two Laurent polynomials and one ordinary polynomial:

$$
F_j,H_j\in A_j[z_1^{\pm1},\ldots,z_p^{\pm1}],\qquad G_j\in A_j[z].
$$

In the Laurent polynomial ring, $F_j=G_j(H_j)$. Each $F_j$ has at most $\ell$ terms, and the degree of $G_j$ in $z$ is at most $2\ell(\ell+1)$.

Suppose $f,g,h\in\mathbb C[x]$ satisfy $f=g\circ h$, with $\deg g>1$, $\deg h>1$ and $\tau(f)\le\ell$. For this parametrization assume that $h(x)$ is not $ax^m+b$ for any $a\in\mathbb C^\times$, $b\in\mathbb C$ and integer $m\ge1$. Then there are an index $j$, a point $P\in V_j(\mathbb C)$ and integers $u_1,\ldots,u_p$ such that

$$
\begin{aligned}
f(x)&=F_j(P,x^{u_1},\ldots,x^{u_p}),\\
g(x)&=G_j(P,x),\\
h(x)&=H_j(P,x^{u_1},\ldots,x^{u_p}).
\end{aligned}
$$

Here $P$ evaluates the coefficients in $A_j$. The same point and the same integer exponents recover $f$ and $h$; $G_j$ is evaluated at that point with its ordinary variable set to $x$.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficient description used to count terms, and [Substitution of one univariate polynomial into another](../../univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md) gives the composition $g\circ h$ and $G_j(H_j)$.
- [Affine Variety](../../../../AlgebraicGeometry/grothendieck-topologies/l-adic-cohomology/katz-betti-bounds/affine-variety.md) describes the affine scheme determined by equations over a field, and [Affine Coordinate Ring](../../../../AlgebraicGeometry/grothendieck-topologies/l-adic-cohomology/katz-betti-bounds/affine-coordinate-ring.md) gives the quotient used when the equations generate the defining ideal over $\mathbb Q$.
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md) describes finite sums indexed by integer exponent vectors over a field; Zannier takes the coefficients of such sums in $A_j$, so evaluating at $P$ gives complex Laurent coefficients.

## Proof depends on

- Theorem A (v1, p. 1), recalled from Zannier's earlier work, bounds $\deg g$ by $2\ell(\ell+1)$ for nonconstant $g,h$ when $\tau(g\circ h)\le\ell$ and $h$ is not of the excluded form in Theorem 2.
- Proposition 2 (v1, p. 4) represents $h$ as a quotient whose numerator and denominator each have a computable term bound depending only on $\ell$; the Laurent polynomial argument on pp. 7–8 turns this into the bound of Theorem 1.
- In the parametrization argument, Theorem 1 bounds the size of the coefficient list and the number of exponents needed to describe the inner polynomial (v1, pp. 7–8).
- Theorem 2* and its reformulation on pp. 7–8 of v1 describe the coefficients by affine varieties and the exponents by integer linear systems, from which the coefficient functions and monomial substitutions give the families of Theorem 2.

## Expansion

Formalize the uniform computable bound first, then the effective families and their simultaneous specialization, keeping the restrictions on nontrivial decompositions local to the second statement.

## Sources

- Umberto Zannier, [*On composite lacunary polynomials and the proof of a conjecture of Schinzel*](https://doi.org/10.1007/s00222-008-0136-8), *Inventiones Mathematicae* **174** (2008), no. 1, 127–138. Locators for [arXiv:0705.0911v1](https://arxiv.org/pdf/0705.0911v1): history, decomposition convention and the earlier Theorem A on p. 1; Theorems 1 and 2 on p. 2; Proposition 2 on p. 4; the joint proof and the passage from Theorem 2* to Theorem 2 on pp. 7–8.
- As Zannier recalls on p. 1 of v1, Rényi and Erdős independently posed the square case; Schinzel proved the result for powers and conjectured an inner term bound for each fixed nonconstant outer polynomial. Theorem 1 makes that bound independent of the outer polynomial.
- Related: [A degree bound from the number of nonconstant terms in a composite polynomial](https://github.com/facebookresearch/atlas-lean/blob/cd7515db4b7edc0dc1c3eae71a6fd888f209a665/graph/roadmap/Algebra/polynomials/squares-of-sparse-polynomials/degree-bounds-for-sparse-polynomial-compositions/degree-bound.md) gives the earlier inequality that counts only positive exponents; it does not parametrize the decompositions.
