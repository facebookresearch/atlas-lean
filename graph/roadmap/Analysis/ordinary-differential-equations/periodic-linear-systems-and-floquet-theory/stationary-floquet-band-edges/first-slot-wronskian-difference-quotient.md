# First-slot difference quotient at the two endpoints

Let $\ell>0$ and let $p\in C^1(\mathbb R)$ and $q,r\in C(\mathbb R)$ be real and $\ell$-periodic, with $p,r>0$. Write $W_x(f,g)=p(x)(f(x)g'(x)-f'(x)g(x))$, where primes denote spatial derivatives.

Fix distinct $a,b\in\mathbb C$. Let $u_a,u_b,v_b$ be complex-valued $C^2$ solutions of $-(py')'+qy=\lambda ry$, with the subscript giving the parameter. No relation between their initial data is assumed. Define $D_{a,b}u=(u_a-u_b)/(a-b)$. Then

$$
W_\ell(D_{a,b}u,v_b)-W_0(D_{a,b}u,v_b)
=\int_0^\ell r(x)u_a(x)v_b(x)\,dx.
$$

The second solution is fixed at $b$ in both endpoint terms.

## Depends on

- [Half-trace for a weighted periodic equation](half-trace-for-a-weighted-periodic-equation.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Weighted Wronskian at two spectral parameters](weighted-wronskian-at-two-spectral-parameters.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Check the subtraction of the equal-parameter Wronskian in the difference quotient preceding (5.124).

## Sources

Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140, §5.6, Lemma 5.30, p. 178, (5.124) and the preceding difference quotient. For the setting and conventions. The identity is derived here.
