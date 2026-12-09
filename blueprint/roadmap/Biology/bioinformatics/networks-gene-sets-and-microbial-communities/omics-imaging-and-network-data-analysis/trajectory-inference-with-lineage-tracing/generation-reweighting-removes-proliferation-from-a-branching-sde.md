# Generation reweighting removes proliferation from a branching SDE

**Setting.** Let $P$ be a probability measure on a sample space $\Omega$ and $\mu_0$ a probability
measure on $\mathbb R^g$ (the founder law). Let $\tau \ge 0$; let the potential $\Psi(t,\cdot)$ be
differentiable for every $t \ge 0$, with $(t,x) \mapsto \nabla\Psi(t,x)$ measurable and
$\nabla\Psi(t,\cdot)$ Lipschitz with one constant for all $t$; and let the division and death rates
$b, d \ge 0$ be measurable in $(t,x)$, with $b + d$ bounded above. Consider an
[independently driven binary branching realization](is-branching-sde.md), with founder law $\mu_0$,
of the gradient SDE $dX_t = -\nabla\Psi(t,X_t)\,dt + \sqrt\tau\,dB_t$ with division rate $b$ and death
rate $d$, and let $\rho_t(m)$ be the [intensity](intensity.md) (expected empirical measure) of the
cells of generation $m$ alive at time $t$.

The **reweighted distribution**

$$\bar\rho_t = \sum_{m\ge0} 2^{-m}\rho_t(m)$$

is a finite measure for every $t$, with $\bar\rho_0 = \mu_0$. For every bounded measurable test
$\theta$, the pathwise reweighted sum $\sum_a 2^{-|a|}\,\theta(X_a(t))$ over the cells $a$ alive at
time $t$, where $|a|$ is the number of divisions in the ancestry of $a$ and $X_a(t)$ its position, is
integrable, and its expectation is $\int\theta\,d\bar\rho_t$.

**Corollary 6.** For every compactly supported $C^2$ test $\theta$ and every $t \ge 0$, the map
$s \mapsto \int \big(L_{\Psi,\tau}\theta - d(s,\cdot)\,\theta\big)\,d\bar\rho_s$, where
$L_{\Psi,\tau}\theta = -\langle\nabla\Psi(s,\cdot),\nabla\theta\rangle + \frac{\tau}{2}\Delta\theta$,
is integrable on $[0,t]$, and

$$\int\theta\,d\bar\rho_t = \int\theta\,d\bar\rho_0 + \int_0^t\!\!\int\big(L_{\Psi,\tau}\theta - d(s,\cdot)\,\theta\big)\,d\bar\rho_s\,ds;$$

that is, $\partial_t \bar\rho = L^*_{\Psi,\tau}\bar\rho - d\,\bar\rho$ in the weak sense.

If the death rate is zero, then for all $t$, $\bar\rho_t$ equals the law $p_t$ at time $t$ of the
founder cell's diffusion path, which solves the underlying non-branching SDE
$dX_t = -\nabla\Psi(t,X_t)\,dt + \sqrt\tau\,dB_t$: weighting each observed cell by $2^{-m}$, where $m$
is its number of recorded divisions, deconvolves proliferation exactly, whatever the (unknown)
division rate $b(t,x)$.

## Informally uses

- [Generation-structured master equation of a branching SDE](generation-structured-master-equation-of-a-branching-sde.md)

## Sources

- E. Ventre, A. Forrow, N. Gadhiwala, P. Chakraborty, O. Angel, G. Schiebinger, "Trajectory inference for a branching SDE model of cell differentiation via lineage tracing", Journal of Mathematical Biology 92(5) (2026) 68, <https://doi.org/10.1007/s00285-026-02375-5> (PMC13090286). Section 3.2, Corollary 6 and its proof, Section 5 (bias under death and subsampling, Proposition 9).
