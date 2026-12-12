# Laplace transform of a Volterra convolution equation

Let $x$ solve the Volterra convolution equation with forcing $f$ and kernel $g$ on $[0,\infty)$. Suppose $f,g,x$ are piecewise continuous and that, for some $M>0$ and $c\in\mathbb R$, their absolute values are bounded by $M e^{ct}$ for all sufficiently large $t$. Write $F,G,X$ for their respective one-sided Laplace transforms.

For real $s>c$ the transformed equation is $X(s)=F(s)+G(s)X(s)$. Thus at such an $s$ with $G(s)\ne1$,

$$
X(s)=\frac{F(s)}{1-G(s)}.
$$

## Depends on

- [Volterra integral equation with a convolution kernel](volterra-equation-with-a-convolution-kernel.md)
- [The one-sided Laplace transform](laplace.md)
- [Convergence of the Laplace transform](laplace-convergent.md)
- [Piecewise Continuous On Nonneg](../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md)
- [Real Exp Solution](../../../ordinary-differential-equations/stability-of-linear-systems/instability-of-linear-delay-equations/real-exp-solution.md): the exponential bound at large times.

## Proof depends on

- [Convergence of the Laplace transform under exponential growth](laplace-convergent-of-is-big-o-exp.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): additivity of the transform.
- [Laplace transform of a causal convolution](laplace-transform-of-a-causal-convolution.md): applied to the signals extended by zero to negative times.

## Expansion

Attach the local integrability and compact-interval bounds for piecewise continuous signals needed to apply the convolution theorem with Lebl’s eventual exponential bound (§6.1.2, pp. 296–297; §6.3.1, Theorem 6.3.1, p. 309).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.1.1, Theorem 6.1.1, p. 295 (linearity); §6.1.2, Theorem 6.1.2, pp. 296–297 (growth bound and convergence, including the piecewise continuous case); §6.3.1, Theorem 6.3.1, p. 309 (convolution); §6.3.3, p. 311, the two transformed equations before Example 6.3.5.
