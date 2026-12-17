# A closed form of positive barred degree is exact on a smaller polydisc

Let $0<s_j<r_j<\infty$ for every coordinate, and let $\eta$ be a smooth $(p,q)$-form on $\Delta_r(w)$ with integers $p\ge0$, $q\ge1$ and $\bar\partial\eta=0$. On $\Delta_s(w)$ there exists a smooth $(p,q-1)$-form $\omega$ such that $\bar\partial\omega=\eta|_{\Delta_s(w)}$. The coordinate radii need not be equal.

## Depends on

- [A polydisc with permitted whole-plane factors](possibly-unbounded-polydisc.md)
- [Dolbeault complex and cohomology](../../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [A bounded-domain area integral solves the scalar barred equation in the interior](area-primitive-on-a-bounded-open-set.md)
- [Bar Deriv Along comm](../bar-deriv-along-comm.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach the coefficient comparison in Exercise 4.4.14, p. 143, identifying the vanishing barred derivatives in later coordinates, and the joint parameter regularity used when assembling the smaller-polydisc primitive in Lemma 4.4.7.

- Prove that if a smooth $(p,q)$-form $\eta$ on $\Delta_r(w)$ with $\bar\partial\eta=0$ involves only $d\bar z_1,\dots,d\bar z_k$ among the barred differentials, and $\eta=d\bar z_k\wedge\tau+\theta$ with $\tau$ and $\theta$ involving only $d\bar z_1,\dots,d\bar z_{k-1}$, then every coefficient of $\tau$ and of $\theta$ is holomorphic in $z_{k+1},\dots,z_n$ (stated without proof in Lebl, 2026, §4.4, proof of Lemma 4.4.7 and Exercise 4.4.14, p. 143).
- Prove that for each coefficient $\tau_{\alpha\beta}$ there is $t$ with $s_k<t<r_k$ such that the solution $\psi_{\alpha\beta}$ of $\partial\psi_{\alpha\beta}/\partial\bar z_k=\tau_{\alpha\beta}$ given by the area integral in $z_k$ over the disc $\Delta_t(w_k)$ is smooth on $\Delta_{r_1}(w_1)\times\dots\times\Delta_{r_{k-1}}(w_{k-1})\times\Delta_t(w_k)\times\Delta_{r_{k+1}}(w_{k+1})\times\dots\times\Delta_{r_n}(w_n)$ and holomorphic in $z_{k+1},\dots,z_n$ (stated without proof in Lebl, 2026, §4.4, remark after Lemma 4.4.6, p. 141, and proof of Lemma 4.4.7, p. 143).

## Related topics

- [The `∂̄`-Poincaré lemma on polydiscs](../../exists-cont-diff-on-bar-deriv-along-sing.md): the base theorem handles (0,1)-forms and finite concentric sup-norm balls. It is not the arbitrary-bidegree statement.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.4, Lemma 4.4.7, p. 143; the parameter statement following Lemma 4.4.6 on p. 141 and Exercise 4.4.14 on p. 143.
