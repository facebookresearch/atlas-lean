# Evaluation and asymptotics of the exponential covariance integral

Fix $T>0$ and $L>0$. Define $\phi(u)=2(u-1+e^{-u})/u^2$ for $u>0$. Then

$$L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\,dx\,dy=\frac{2(TL-1+e^{-TL})}{(TL)^2}=\phi(TL).$$

Moreover, $\lim_{u\to\infty}u\,\phi(u)=2$.

## Depends on

None.

## Proof depends on

- [Double integral of the exponential kernel over a square](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-integral-exp-neg-mul-abs-sub.md)
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md)
- [Quotients by functions tending to infinity](../../../Order/filters/filters-at-infinity-and-ordered-limits/quotients-by-functions-tending-to-infinity/quotients-by-functions-tending-to-infinity.md)

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, Appendix 3, “Ancestry variance under a Markov model of ancestry”, the display after Equation (A16) and the regime $(q_1+q_2)L\gg0$ after it.
