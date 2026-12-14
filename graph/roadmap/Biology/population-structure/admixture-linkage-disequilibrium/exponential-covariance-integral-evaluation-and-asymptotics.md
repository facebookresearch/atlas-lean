# Evaluation and asymptotics of the exponential covariance integral

Fix $T>0$ and $L>0$. Define $\phi(u)=2(u-1+e^{-u})/u^2$ for $u>0$. Then

$$L^{-2}\int_0^L\int_0^L e^{-T|x-y|}\thinspacedx\thinspacedy=\frac{2(TL-1+e^{-TL})}{(TL)^2}=\phi(TL).$$

Moreover, for every $u>0$, $0<\phi(u)<1$, $\lim_{u\to0^+}\phi(u)=1$ and $\lim_{u\to\infty}u\thinspace\phi(u)=2$.

## Proof depends on

Elementary single- and double-integral calculus and real limits give the closed form, the bounds and the limits.

## Expansion

Evaluate the double integral by splitting on $y>x$ and $y<x$. Establish the closed form. Establish $0<\phi(u)<1$ for $u>0$. Establish the limit at $0^+$ by Taylor expansion. Establish the large-$u$ asymptotics by multiplying by $u$.

## Sources

- S. Gravel, *Population genetics models of local ancestry*, Genetics 191 (2012), 607–619, <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, Appendix 3, Ancestry variance under a Markov model of ancestry, integral evaluation.
