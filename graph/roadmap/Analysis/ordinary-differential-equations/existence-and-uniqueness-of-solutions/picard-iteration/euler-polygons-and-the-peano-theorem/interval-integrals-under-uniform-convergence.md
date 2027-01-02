# Interval integrals under uniform convergence

Let $a,b\in\mathbb R$, $J=[\min(a,b),\max(a,b)]$, and let $\mu$ be a locally finite Borel measure on $\mathbb R$. Let $E$ be a real normed space and $\mathcal F$ a countably generated filter on an index set $A$. For $i\in A$, let $F_i:\mathbb R\to E$, and let $f:\mathbb R\to E$.

Suppose that $F_i$ is continuous on $J$ eventually along $\mathcal F$ and that $F_i$ converges uniformly to $f$ on $J$ along $\mathcal F$. Then the [oriented interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) satisfy

$$
\int_a^b F_i(s)\,d\mu(s)\longrightarrow\int_a^b f(s)\,d\mu(s)
\qquad\text{along }\mathcal F.
$$

The integral uses $(a,b]$ for $a<b$, the negative of the integral over $(b,a]$ for $b<a$, and zero for $a=b$. A Bochner integral is taken to be zero if the integrand is not integrable or $E$ is not complete. The filter may be improper, in which case every convergence assertion along it holds.

## Sources

- Mathlib, [`TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L182-L186).
