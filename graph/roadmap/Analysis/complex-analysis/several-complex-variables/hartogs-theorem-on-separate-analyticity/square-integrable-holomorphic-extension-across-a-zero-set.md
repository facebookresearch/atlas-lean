# Square-integrable holomorphic extension across a zero set

Let $U\subseteq\mathbb C^n$ be a domain, $n\ge1$, and let $g$ be holomorphic on $U$ and not identically zero. Put $X=\{z\in U:g(z)=0\}$. Every square-integrable holomorphic function $f$ on $U\setminus X$ extends uniquely to a holomorphic function on $U$ with the same squared integral. Thus restriction identifies $A^2(U)$ isometrically with $A^2(U\setminus X)$, using ordinary Lebesgue volume on both sets. No smoothness of $X$ or pointwise bound for $f$ near $X$ is assumed.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is joint complex differentiability on the indicated open set.
- [Zero Set](../analytic-nullstellensatz/zero-set.md): the set removed here is the zero set of a single holomorphic function; multiplicities are not part of the data.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $A^2$ uses holomorphic representatives, with squared norm $\int |f|^2\,dV$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the open set $U$ is nonempty and connected.

## Proof depends on

- [The complement of the zero set is dense](../zero-sets-of-holomorphic-functions/subset-closure-set-of-ne-zero.md): fix $p\in X$. A small ball about $p$ contained in $U$ has a point where $g\ne0$. Use the complex line through the two points as the last coordinate axis, translating $p$ to the origin and making a unitary change of coordinates. The central slice of $g$ is not identically zero.
- [Generalized tube lemma for a product of two compact sets](../../../../Topology/compactness/generalized-tube-lemma.md): choose a small circle $|\xi|=r$ in that slice on which $g$ has no zeros, since its zero at the origin is isolated. By compactness a common annular neighborhood of this circle is zero-free for all nearby base coordinates $s\in\mathbb C^{n-1}$. Take the resulting bounded cylinder inside $U$, including its rim.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/finite-zeros-in-ball-of-not-identically.md): every vertical disc of this cylinder has finitely many zeros: its slice function is holomorphic past the rim and nonzero there.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): set $h=|f|^2$ off $X$ and $h=0$ on $X$. Integrate the bounded truncations $\min(h,N)$ first on vertical discs and then over the base. Applied instead to the indicator of $X$, the same formula gives zero volume in the cylinder, since its vertical sections are finite.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): let $N$ increase to infinity in the two integrals. The integral over the base of the vertical $h$-integrals is finite; those integrals are therefore finite for almost every $s$. For each such $s$, the one-variable square-integrable puncture theorem extends $f(s,\cdot)$ across the finitely many zeros, one at a time.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): for these base points, the filled slice is holomorphic past the rim. At $|w|<r$ its value is $F(s,w)=(2\pi i)^{-1}\int_{|\xi|=r} f(s,\xi)/(\xi-w)\,d\xi$, with positive orientation. The right-hand side is defined for **every** nearby $s$, not only almost every $s$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): the circle stays in the zero-free annulus. On compact parameter neighborhoods inside the cylinder, the denominator is bounded away from zero, and the integrand and its first parameter derivatives are uniformly bounded along the circle. Differentiating the integral gives joint holomorphy of $F$.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): the good base points are dense because each nonempty open ball has positive volume. At a point $(s,w)$ off $X$ use good base points tending to $s$ with $w$ fixed, staying off $X$ by openness. Continuity gives $F(s,w)=f(s,w)$. Since $U\setminus X$ is dense, local extensions glue uniquely. A countable cover by such cylinders near $X$ gives zero volume for $X$, so the integral is unchanged. In dimension one the same conclusions follow directly from puncture removal at the isolated zeros, with no base parameters.

## Expansion

Attach square-integrable removal at a puncture of a one-variable disc, posed as an exercise in Exercise 5.2.3(a), p. 161, to fill the isolated zeros on each square-integrable vertical slice.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=161), v4.5 (December 9, 2026), §5.2. The identification across a holomorphic zero set is posed as an exercise in Exercise 5.2.3(b), printed p. 161; part (a) on that page is the one-variable puncture input. The zero-free circle and Cauchy integral in a fixed direction are used in the proof of Theorem 1.6.1, pp. 40–41, under a different hypothesis, local boundedness. The almost-everywhere slice argument above verifies part (b) without assuming that bound.
