# Elliptic functions with identical zeros and poles

Let $f$ and $g$ be nonconstant doubly periodic meromorphic functions on $\mathbb C$ with the same full lattice of periods. Suppose they have the same zeros and the same poles, and that the two orders agree at each such point. Then there is a scalar $c\in\mathbb C\setminus\{0\}$ such that

$$
g(z)=c\,f(z)
$$

at every $z$ outside their common pole set, including their common zeros. Here doubly periodic means that there are two periods linearly independent over $\mathbb R$; equality is asserted for the ordinary meromorphic functions, not for arbitrary values assigned at their poles.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Elliptic functions](../is-elliptic-function.md)
- [Lattice-periodic functions](../is-lattice-periodic.md)
- [Multiplicity of a root of $f = w$](../../../complex-analysis/entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md)
- [Pole multiplicity](pole-multiplicity.md)
- [Order of a meromorphic function at a point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-order-at.md)

## Proof depends on

- [Vanishing on a punctured neighbourhood](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/accumulating-zeros-of-a-meromorphic-germ/vanishing-on-a-punctured-neighbourhood.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Order of a meromorphic function as a local factorisation](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/meromorphic-order-eq-int-iff.md)
- [Equal meromorphic orders and holomorphic extension of a quotient](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/equal-orders-and-holomorphic-extension-of-a-quotient.md)
- [Holomorphic functions are continuous](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-implies-continuous.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [The normal form of a pole-free elliptic function is constant](../elliptic-functions-without-poles-are-constant.md)

## Expansion

- Finiteness and equality of the signed orders at every point.
- A nowhere-zero entire extension of the quotient with the common periods.
- Proportionality at every point outside the common pole set.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, §9.2, Proposition 9.5 and its proof, printed p. 91 (not read; unverified); the nonconstant convention and period lattice are defined in §9.1, p. 90 (not read; unverified).
- Pinned Mathlib: [factorization at finite meromorphic order](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L95-L98).
