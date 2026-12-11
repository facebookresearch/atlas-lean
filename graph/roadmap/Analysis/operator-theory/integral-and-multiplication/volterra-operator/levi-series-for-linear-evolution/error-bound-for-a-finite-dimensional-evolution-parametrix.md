# Short-time error bound for a finite-dimensional evolution parametrix

Let $L$ be a linear endomorphism of a finite-dimensional normed vector space and let $K(t)$ be a differentiable operator family starting from the identity. Its defect is $R(t)=LK(t)-K'(t)$. Write $Q$ for right time convolution with $R$, so $(Qf)(t)=\int_0^t f(t-s)R(s)\,ds$. Suppose $\alpha\ge0$ and $\|R(s)\|\le C s^\alpha$ for $0<s\le T$, where $T>0$ and $C\ge0$. Write $P(t)=e^{tL}=\sum_{j\ge0}t^jL^j/j!$. For an operator path $G$ set $\|G\|_{[0,t]}=\max_{0\le s\le t}\|G(s)\|$ when the maximum exists. Then for $0<t\le T$,

$$
\|P-K\|_{[0,t]}\le\frac{C}{\alpha+1}\exp(Ct^{\alpha+1})\,\|K\|_{[0,t]}\,t^{\alpha+1}.
$$

In particular the error is $O(t^{\alpha+1})$ as $t\downarrow0$.

## Depends on

- [Right time convolution with the defect of an approximate evolution](right-time-convolution-with-the-evolution-defect.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Recovery of the evolution operator by the Levi correction series](reconstruction-of-linear-evolution-from-its-defect.md)
- [Factorial majorant for the iterated defect kernel](factorial-estimate-for-the-iterated-defect-kernel.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norm-submultiplicative.md)
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=367), UC San Diego lecture notes, June 9, 2003, Chapter 60, Proposition 60.1, estimate (60.12) and the path norm immediately after it, p. 1146; proof, (60.13), p. 1147.
