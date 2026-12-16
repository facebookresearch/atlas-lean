# Causal impulse response of a scalar differential equation

Let $n\ge1$, let $a_0,\ldots,a_n$ be real numbers with $a_n\ne0$, and let $L=a_n D^n+\cdots+a_1D+a_0$ be the corresponding scalar constant-coefficient differential operator. A causal impulse response of $L$ is a function $h:\mathbb R\to\mathbb R$, locally integrable with respect to Lebesgue measure, with $h(t)=0$ for every $t<0$, that solves $Lh=\delta_0$ in the distributional sense:

$$\sum_{k=0}^{n}(-1)^k a_k\int_{\mathbb R}h(t)\,\varphi^{(k)}(t)\,dt=\varphi(0)$$

for every smooth compactly supported [test function](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) $\varphi:\mathbb R\to\mathbb R$, where $\varphi^{(k)}$ is the $k$-th derivative of $\varphi$.

## Remarks

The source's claims beyond the statement above. The zero initial data are taken before the impulse, not as a requirement that the right derivatives vanish after it: for the impulse response of $x''+\omega_0^2x=\delta$, the initial condition is $x'(0^-)=\lim_{t\uparrow0}x'(t)=0$, and $x'$ has a jump at $t=0$ (Lebl, 2026, *Notes on Diffy Qs*, version 6.11, §6.4.3, Remark 6.4.2, p. 316).

## Related topics

- [The full derivative of a distribution](../../distributions/distributional-derivatives/exists-fderiv-distribution.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.4.2, p. 314 (action of a point impulse), and §6.4.3, pp. 315–316 (definition, initial-data convention in Remark 6.4.2, and constant-coefficient equations).
