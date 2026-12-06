# Radial homotopy on a star-shaped open set

Let $U\subseteq\mathbb R^m$ be open, and fix $a\in U$ such that $a+t(x-a)\in U$ whenever $x\in U$ and $0\le t\le1$. For a smooth real $k$-form $\omega$ on $U$, $k\ge1$, define a $(k-1)$-form by

$$
(K_k\omega)_x(v_1,\ldots,v_{k-1})=
\int_0^1 t^{k-1}\omega_{a+t(x-a)}(x-a,v_1,\ldots,v_{k-1})\,dt .
$$

Then $K_k\omega$ is smooth on $U$, and on this whole open set

$$
d(K_k\omega)+K_{k+1}(d\omega)=\omega .
$$

In particular, if $d\omega=0$, the formula gives a single primitive on $U$. The identity holds without this closedness assumption. In degree zero the endpoint term at $a$ survives: $K_1(df)(x)=f(x)-f(a)$.

## Why the identity holds

Write $r=x-a$ and $h_t(x)=a+tr$. The first argument of the integrand is the velocity of $h_t(x)$ in time. Each of the other arguments is transported by $D_xh_t=t\,\mathrm{id}$, accounting for the $k-1$ powers of $t$. The segment condition puts $U\times[0,1]$ inside the open set of pairs $(x,t)$ where $h_t(x)\in U$. In a fixed basis the integrand therefore has smooth coefficients there, including near both time endpoints. Fixed-interval integration preserves smoothness in $x$; alternation in the free vectors is preserved by integration.

Test the left side on constant vectors $v_1,\ldots,v_k$. In $d(K_k\omega)$ differentiate under the integral, omitting $v_j$ in turn and differentiating in direction $v_j$ with sign $(-1)^{j-1}$. Differentiating the **inserted** vector $r$ gives $v_j$: moving it from the first position back to position $j$ contributes that same sign. These $k$ terms thus add to $k t^{k-1}\omega_{h_t(x)}(v_1,\ldots,v_k)$. Differentiating the coefficients instead contributes a factor $t$ from $h_t$; those terms cancel the terms of $K_{k+1}(d\omega)$ that omit a $v_j$, since $r$ precedes every $v_j$ there. The term omitting $r$ remains. The two surviving contributions are exactly

$$
\frac{d}{dt}\left[t^k\omega_{h_t(x)}(v_1,\ldots,v_k)\right].
$$

Integrating gives its value at $1$ minus its value at $0$. For $k\ge1$ these are $\omega_x(v_1,\ldots,v_k)$ and zero. For functions, integrate the derivative of $f(h_t(x))$ instead. For example, on the plane with centre $0$, $K_2(dx\wedge dy)=(x\,dy-y\,dx)/2$; differentiating recovers the area form, including its sign.

## Expansion

Statement prerequisites:

- [Smooth forms on an open set, in the identity chart](../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/smooth-forms.md)
- [Exterior differentiation, in the identity chart](../../../AlgebraicGeometry/not-yet-classified/manifold-differential-forms/exterior-derivative.md)

Proof prerequisites:

- [Evaluation of the exterior derivative on fixed vectors](../../calculus-in-normed-spaces/exterior-derivative-on-fixed-vectors.md)
- [Smoothness of fixed-interval integrals](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/smoothness-of-fixed-interval-integrals.md)
- [Differentiation in the parameter of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), [cylinder and homotopy formulas, 10.7–10.8](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=134), [Theorem 10.17 and Example 10.18](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=137), and [Exercises 10.3 and 10.7](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=142). Exercise 10.7 gives the radial formula on coordinate monomials about the origin; translating the centre and using the segment condition gives the formula on $U$.
- L. Sadun, *Notes on Differential Forms*, [arXiv:1604.07862v1, ch. 5, §3, pp. 35–37](https://arxiv.org/pdf/1604.07862v1#page=35), for the cancellation in the fibre integral and the Euclidean exactness consequence.
- [Differential geometry roadmap, §6.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2428-L2435).
