# Boundary limits of the endpoint integrals for heat flow on a half-line

Let $k>0$ and $\sigma<T$, let $p,q\colon[\sigma,T]\to\mathbb R$ be continuous, and let $G_D,G_N$ be the [reflected heat kernels](reflected-heat-kernels-on-the-positive-half-line.md). For $x>0$ and $\sigma<t\le T$ put

$$
P(x,t)=k\int_\sigma^t\partial_yG_D(x,0,t-\tau)\,p(\tau)\,d\tau,\qquad
Q(x,t)=-k\int_\sigma^tG_N(x,0,t-\tau)\,q(\tau)\,d\tau .
$$

1. $P$ and $Q$ have continuous derivatives in $t$ and of all orders in $x$ and satisfy $w_t=kw_{xx}$ for $x>0$, $\sigma<t\le T$, where the derivative in $t$ at $t=T$ is taken from the left. Moreover $|P|\le\max|p|$.
2. As $x\downarrow0$, $P(x,t)\to p(t)$ uniformly for $t\in[\sigma',T]$, for every $\sigma'\in(\sigma,T)$. If $p(\sigma)=0$, then $P$, with the values $p(t)$ at $x=0$ and $0$ at $t=\sigma$, is continuous on $[0,\infty)\times[\sigma,T]$.
3. $Q$ extends to a bounded continuous function on $[0,\infty)\times[\sigma,T]$ that vanishes at $t=\sigma$. For every $t\in(\sigma,T]$ this extension has the one-sided derivative $\partial_xQ(0,t)=q(t)$.

## Depends on

- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [The heat kernel solves the heat equation](../../heat-kernel-has-deriv-at-time-eq-laplaci.md)
- [First spatial derivative of the heat kernel](../../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-dx.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Mean value theorem](../../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Gaussian integral](../../../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the total mass $1$ of the common density of the two boundary kernels in the elapsed time, and for the concentration of its mass at $0$

## Expansion

A further page can treat integrable $p$ and $q$. The proof uses that both boundary kernels lead to the same probability density in the elapsed time, which concentrates at $0$ as $x\downarrow0$.

## Sources

- ATLAS, [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md), for the definition of the kernels only. The statement and its proof are derived here.
