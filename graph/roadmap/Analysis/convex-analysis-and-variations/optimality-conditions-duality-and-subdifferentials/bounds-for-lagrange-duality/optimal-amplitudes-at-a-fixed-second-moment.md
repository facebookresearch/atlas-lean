# Maximizing $\mathbb E[Kv]$ over amplitudes $0\le v\le1$ with $\mathbb E v^2=p$

Let $(\Omega,\mathcal F,\mu)$ be a probability space, $K:\Omega\to[0,\infty)$ an $\mathcal F$-measurable square-integrable function, $q=\mu(K>0)$, and for $0\le p\le1$ let $V_p$ be the set of $\mathcal F$-measurable functions $v:\Omega\to[0,1]$ with $\int v^2\,d\mu=p$; write $\mathbb E$ for integration against $\mu$. Then $V_p$ is nonempty and $\sup_{v\in V_p}\mathbb E[Kv]$ is attained, as follows.

1. For $0<p<q$ there is a unique $a>0$ with $\mathbb E\min(1,K/a)^2=p$. The function $v_*=\min(1,K/a)$ lies in $V_p$, $\mathbb E[Kv_*]=\mathbb E[K\min(1,K/a)]$ is the maximum, and every maximizer equals $v_*$ $\mu$-almost everywhere.
2. For $q\le p\le1$ the maximum is $\mathbb EK$, and $v\in V_p$ is a maximizer if and only if $v=1$ almost everywhere on $\{K>0\}$; such $v$ exist, and on $\{K=0\}$ they are exactly the $v$ with $0\le v\le1$ and $\int_{K=0}v^2\,d\mu=p-q$.
3. For $p=0$, $V_0$ consists of the $v$ that vanish almost everywhere, with value $0$.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): integrating the pointwise bound $Kv-\tfrac a2v^2\le Kv_*-\tfrac a2v_*^2$.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): to pass to the extended nonnegative integral in the equality case.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): with the constant $1$, $\mathbb EK\le(\mathbb EK^2)^{1/2}<\infty$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of $a\mapsto\mathbb E\min(1,K/a)^2$ and its limits $q$ at $0^+$ and $0$ at $\infty$.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): for the almost-everywhere uniqueness of the maximizer.
- For $k\ge0$ and $a>0$, the unique maximizer of $v\mapsto kv-\tfrac a2v^2$ on $[0,1]$ is $\min(1,k/a)$ (plain text).

## Expansion

- Formalize the optimal amplitudes at a fixed second moment.

## Sources

- The result is derived here.
