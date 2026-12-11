# Factorial majorant for the iterated defect kernel

Let $L$ be a linear endomorphism of a finite-dimensional normed vector space and let $K(t)$ be a differentiable operator family starting from the identity. Its defect is $R(t)=LK(t)-K'(t)$. Write $Q$ for right time convolution with $R$, so $(Qf)(t)=\int_0^t f(t-s)R(s)\,ds$. Suppose $\alpha\ge0$ and $\|R(s)\|\le C s^\alpha$ for $0<s\le T$, where $T>0$ and $C\ge0$. For $0<t\le T$ and every integer $m\ge0$, with $Q^0R=R$,

$$
 \|(Q^mR)(t)\|\le (Ct^\alpha)^{m+1}\frac{t^m}{m!}.
$$

Consequently the correction kernel $V(t)=\sum_{m=0}^\infty(Q^mR)(t)$ converges absolutely in operator norm and satisfies

$$\|V(t)\|\le Ct^\alpha\exp(Ct^{\alpha+1}).$$

## Depends on

- [Right time convolution with the defect of an approximate evolution](right-time-convolution-with-the-evolution-defect.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Normal convergence of a series of functions on a set](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/converges-normally-on.md): absolute convergence here means summability of the norms at each fixed time.

## Proof depends on

- [Ordered-simplex formula for defect convolution iterates](ordered-simplex-formula-for-defect-convolution-iterates.md)
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norm-submultiplicative.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Volume of a simplex as a determinant](../../../../../Geometry/euclidean-geometry/solid-and-spherical/simplex-volumes-and-cayley-menger/simplex-volume-determinant.md): the ordered time simplex has volume $t^m/m!$.
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/real-exponential-power-series.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=367), UC San Diego lecture notes, June 9, 2003, Chapter 60, Proposition 60.1, (60.11), p. 1146, and the simplex-volume bound and exponential majorant in its proof, p. 1147.

## Related topics

- [Pointwise factorial bound for powers of the Volterra operator](../pow-volterra-operator-apply-norm-le.md): the scalar constant-kernel case on the unit interval.
