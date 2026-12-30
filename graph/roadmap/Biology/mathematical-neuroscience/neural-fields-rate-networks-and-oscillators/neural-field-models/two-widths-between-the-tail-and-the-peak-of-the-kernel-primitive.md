# Two widths at a level between the tail and the peak of the kernel primitive

Let $w$ and $x_0$ be as in [Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md): $w$ is continuous, even and integrable, $x_0>0$, $w>0$ on $[0,x_0)$ and $w<0$ on $(x_0,\infty)$. Let $W(x)=\int_0^xw$, $W_m=W(x_0)=\max_{x>0}W(x)$ and $W_\infty=\int_0^\infty w=\lim_{x\to\infty}W(x)$.

1. $W$ is strictly increasing on $[0,x_0]$ and strictly decreasing on $[x_0,\infty)$, and $W(x)>W_\infty$ for all $x\ge x_0$. In particular $W_\infty<W_m$ and $0<W_m$.
2. For every $c$ with $\max(0,W_\infty)<c<W_m$ the equation $W(a)=c$ has exactly two solutions $a>0$. They satisfy $a_1<x_0<a_2$, $w(a_1)>0$ and $w(a_2)<0$.
3. For $c>W_m$ the equation $W(a)=c$ has no solution $a>0$. This holds in particular if $c>\int_0^\infty|w|$.

## Depends on

- [Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md)
- [Kernel Primitive](../../amari-neural-field-bump-solutions/kernel-primitive.md)

## Proof depends on

- The derivative of $x\mapsto\int_0^xw$ is $w$ for a continuous $w$ (`intervalIntegral.integral_hasDerivAt_right` in Mathlib)
- [Intermediate values on a preconnected domain](../../../../Topology/ordered-topological-spaces/intermediate-value-theorem/intermediate-values-on-a-preconnected-domain.md), applied to $W$ on the closed intervals $[0,x_0]$ and $[x_0,y]$

## Expansion

A source check compares the statement with the treatment of bump widths in Amari's article cited below.

## Sources

- S. Amari, Dynamics of pattern formation in lateral-inhibition type neural fields, Biol. Cybern. 27 (1977), 77–87 (not read; unverified), <https://doi.org/10.1007/bf00337259>, as background.

The statement in this form and its proof are derived here.
