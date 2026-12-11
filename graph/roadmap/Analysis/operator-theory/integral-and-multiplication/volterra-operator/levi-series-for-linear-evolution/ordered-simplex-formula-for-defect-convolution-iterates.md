# Ordered-simplex formula for defect convolution iterates

Let $L$ be a linear endomorphism of a finite-dimensional normed vector space and let $K(t)$ be a differentiable operator family starting from the identity. Its defect is $R(t)=LK(t)-K'(t)$. Write $Q$ for right time convolution with $R$, so $(Qf)(t)=\int_0^t f(t-s)R(s)\,ds$. Suppose $\alpha\ge0$ and $\|R(s)\|\le C s^\alpha$ for $0<s\le T$, where $T>0$ and $C\ge0$. For an operator-valued function $f$ on $[0,T]$ for which the iterated integrals below converge absolutely, an integer $m\ge1$ and $0<t\le T$, let $s_0=0$ and $d_j=s_j-s_{j-1}$. Iterating $Q$ gives

$$
 (Q^mf)(t)=\int_{0\le s_1\le\cdots\le s_m\le t}
 f(t-s_m)\,R(d_m)\cdots R(d_1)\,ds_1\cdots ds_m.
$$

The defect factors are ordered from $j=m$ on the left down to $j=1$ on the right.

## Depends on

- [Right time convolution with the defect of an approximate evolution](right-time-convolution-with-the-evolution-defect.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=367), UC San Diego lecture notes, June 9, 2003, Chapter 60, (60.4), p. 1145; iterated convolution and its ordered integration region, (60.6)–(60.7), p. 1146.
