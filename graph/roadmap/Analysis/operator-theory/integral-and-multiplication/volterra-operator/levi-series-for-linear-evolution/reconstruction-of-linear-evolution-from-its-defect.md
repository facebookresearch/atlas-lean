# Recovery of the evolution operator by the Levi correction series

Let $L$ be a linear endomorphism of a finite-dimensional normed vector space and let $K(t)$ be a differentiable operator family starting from the identity. Its defect is $R(t)=LK(t)-K'(t)$. Write $Q$ for right time convolution with $R$, so $(Qf)(t)=\int_0^t f(t-s)R(s)\,ds$. Suppose $\alpha\ge0$ and $\|R(s)\|\le C s^\alpha$ for $0<s\le T$, where $T>0$ and $C\ge0$. Write $P(t)=e^{tL}=\sum_{j\ge0}t^jL^j/j!$. Define $V(t)=\sum_{m\ge0}(Q^mR)(t)$ and $Q^0K=K$. Both series in the following construction converge, and for $0<t\le T$ the exact evolution can be written in either form

$$
 P(t)=\sum_{m=0}^{\infty}(Q^mK)(t)
     =K(t)+\int_0^t K(t-s)V(s)\,ds.
$$

## Depends on

- [Right time convolution with the defect of an approximate evolution](right-time-convolution-with-the-evolution-defect.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Ordered-simplex formula for defect convolution iterates](ordered-simplex-formula-for-defect-convolution-iterates.md)
- [Factorial majorant for the iterated defect kernel](factorial-estimate-for-the-iterated-defect-kernel.md)
- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md)
- [Global existence and uniqueness for homogeneous linear ODEs](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Expansion

Attach the regrouping of iterated right convolutions and the differentiation of the correction term in Driver’s (60.9)–(60.11) and proof of Proposition 60.1, pp. 1146–1147.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=367), UC San Diego lecture notes, June 9, 2003, Chapter 60, (60.1)–(60.4), p. 1145; Proposition 60.1, (60.5), (60.9)–(60.11), p. 1146 and its proof, p. 1147.
