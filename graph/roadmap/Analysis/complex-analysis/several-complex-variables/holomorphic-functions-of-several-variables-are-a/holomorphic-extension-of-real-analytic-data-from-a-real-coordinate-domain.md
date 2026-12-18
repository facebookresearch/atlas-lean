# Holomorphic extension of real-analytic data from a real coordinate domain

Let $U$ be a connected open subset of $\mathbb R^n$, embedded as the real coordinate slice in $\mathbb C^n$. Suppose $f:U\to\mathbb C$ is real-analytic: about each $a\in U$ it agrees on a real neighborhood with an absolutely convergent power series in $x-a$ with complex coefficients. There is a connected open set $V\subseteq\mathbb C^n$ containing $U$ on which there is exactly one holomorphic function $F:V\to\mathbb C$ with $F|_U=f$. The neighborhood $V$ may depend on $f$; the uniqueness is of the function on the chosen neighborhood, not of the neighborhood itself.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): for real-valued functions the linked definition uses total-degree Taylor sums on a ball; the hypothesis above specifies absolute convergence for the complex data.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): both domains are connected, in their respective real and complex ambient spaces.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): on the complex neighborhood the extension must be differentiable over the complex scalars.

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): at a real center $a$, use the same coefficients with complex arguments. On a smaller closed polydisc the monomials are majorized by their moduli at a real point $a+t$ inside the convergence box: $|(z-a)^\alpha|\le t^\alpha$ coordinatewise. Summing by total degree gives a uniformly convergent series there.
- [Analytic On Nhd of tendsto Locally Uniformly On](../locally-uniform-limits-of-holomorphic-functions/analytic-on-nhd-of-tendsto-locally-unifo.md): the truncations are holomorphic polynomials, so these locally uniform sums are holomorphic.
- [Holomorphic maps of several complex variables are analytic](analytic-on-nhd-of-differentiable-on.md): for any two holomorphic candidate extensions, their difference is complex analytic near each point of their common open domain. This justifies using its Taylor coefficients even when one candidate was not constructed by the power-series argument.
- [Eventually Eq zero of taylor Coeff eq zero](../rings-of-convergent-power-series/eventually-eq-zero-of-taylor-coeff-eq-ze.md): choose a point $a$ in the open real box of agreement and translate it to the origin. On that box each real coordinate derivative of the difference vanishes and equals the corresponding complex partial. These partials are holomorphic, so induction gives zero for every mixed coordinate derivative at $a$. All Taylor coefficients of the translated difference vanish, hence the difference is zero on a complex neighborhood of $a$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): choose the real-centered polydiscs small enough that their real traces lie in the boxes of absolute convergence to $f$ at their respective centers. Any nonempty intersection is convex and contains an open real box: taking real parts of an intersection point keeps it inside both polydiscs. The local sums agree first on that box and then on the whole intersection by real-slice uniqueness. They glue on the union, which is connected because it contains the connected set $U$ and every polydisc meets $U$. The same uniqueness argument applies on this union.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=105), v4.5 (December 9, 2026), §3.1, Proposition 3.1.3 and its gluing proof, printed p. 105; [Definition 3.1.1 and Lemma 3.1.2, p. 104](https://www.jirka.org/scv/scv.pdf#page=104), for real analyticity and the real-slice uniqueness argument.
- Pinned Mathlib: [iterated Fréchet derivatives of an analytic map are analytic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Analytic.lean#L281-L289).
