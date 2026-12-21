# Elliptic functions with identical zeros and poles

Let $f$ and $g$ be nonconstant doubly periodic meromorphic functions on $\mathbb C$ with the same full lattice of periods. Suppose they have the same zeros and the same poles, and that the two orders agree at each such point. Then there is a scalar $c\in\mathbb C\setminus\{0\}$ such that

$$
g(z)=c\,f(z)
$$

at every $z$ outside their common pole set, including their common zeros. Here doubly periodic means that there are two periods linearly independent over $\mathbb R$; equality is asserted for the ordinary meromorphic functions, not for arbitrary values assigned at their poles.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Elliptic functions](../is-elliptic-function.md): elliptic here means meromorphic and doubly periodic, with nonconstancy also assumed.
- [Lattice-periodic functions](../is-lattice-periodic.md): each lattice element is a period; the full period group is $\Lambda$ under the hypothesis here.
- [Multiplicity of a root of $f = w$](../../../complex-analysis/entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): orders of zeros refer to their multiplicities as roots at value zero.
- [Pole multiplicity](pole-multiplicity.md): orders of poles are counted positively.

## Proof depends on

- [Local normal form at a zero, meromorphic order](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/exists-eq-pow-of-meromorphic-order-at-eq.md): at a common zero of order $m$, the functions are $u^m$ and $v^m$ in local coordinates with simple zeros. The ratio $v/u$ has a finite nonzero limit, the ratio of the coordinate derivatives. At a common pole apply the zero calculation to the reciprocals.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): after cancellation of matching local orders the quotient extends across each common zero and pole.
- [The normal form of a pole-free elliptic function is constant](../elliptic-functions-without-poles-are-constant.md): the entire doubly periodic extension of the quotient is constant.

## Expansion

Attach the signed-order factorization at the common points (for poles, apply the zero normal form to the holomorphically extended reciprocals) used to extend the nonvanishing quotient in Proposition 9.5, p. 91.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.2](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=6), Proposition 9.5 and its proof, printed p. 91; the nonconstant convention and period lattice are defined in §9.1, p. 90.
- Pinned Mathlib: [factorization at finite meromorphic order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L95-L98).
