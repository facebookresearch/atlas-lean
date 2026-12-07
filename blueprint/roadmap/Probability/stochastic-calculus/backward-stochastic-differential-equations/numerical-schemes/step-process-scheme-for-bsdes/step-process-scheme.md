# Step-process scheme

In the setting of the [decoupled FBSDE with a path-dependent terminal value](decoupled-fbsde-with-a-path-dependent-terminal-value.md),
let $\pi : 0 = t_0 < \dots < t_n = T$ be a partition, $X^{\pi}$ the [Euler scheme](euler-scheme-for-the-forward-diffusion.md), and
$\xi^{\pi}$ a square-integrable $\mathcal F_T$-measurable terminal value (for instance $\Phi(\hat X^{\pi})$). The *step-process scheme* defines
$(Y^{\pi}, Z^{\pi})$ backward on $[0, T]$: $Y^{\pi}_{t_n} = \xi^{\pi}$ and $Z^{\pi, 1}_{t_n} = 0$, and for $i = n, n - 1, \dots, 1$,

$$
Y^{\pi}_t = Y^{\pi}_{t_i} + f\bigl(t_i, X^{\pi}_{t_i}, Y^{\pi}_{t_i}, Z^{\pi, 1}_{t_i}\bigr)\Delta t_i - \int_t^{t_i}Z^{\pi}_r\,dW_r,\qquad t \in [t_{i-1}, t_i),
\qquad
Z^{\pi, 1}_{t_{i-1}} = \frac{1}{\Delta t_i}E\Bigl[\int_{t_{i-1}}^{t_i}Z^{\pi}_r\,dr \Bigm| \mathcal F_{t_{i-1}}\Bigr],
$$

where, on each interval, $(Y^{\pi}, Z^{\pi})$ is the solution on $[0, t_i]$, restricted to $[t_{i-1}, t_i)$, of the BSDE with generator $0$ and
terminal value

$$
\eta_i = Y^{\pi}_{t_i} + f(t_i, X^{\pi}_{t_i}, Y^{\pi}_{t_i}, Z^{\pi, 1}_{t_i})\Delta t_i;
$$

this page assumes that each $\eta_i$ is square integrable (the source derives this under its Assumption 2.3), and then each step
exists and is unique by the [existence and uniqueness theorem for Lipschitz generators](../../bsde-exists-unique.md), applied with
generator $0$, horizon $t_i$ and the $\mathcal F_{t_i}$-measurable terminal value $\eta_i$. A partition is *$K$-uniform*, for a constant $K > 0$, if $\Delta t_i \ge |\pi|/K$ for $i = 1, \dots, n$.

## Depends on

- [Decoupled FBSDE with a path-dependent terminal value](decoupled-fbsde-with-a-path-dependent-terminal-value.md)
- [Euler scheme for the forward diffusion](euler-scheme-for-the-forward-diffusion.md)
- [Conditional expectation given a σ-field](../../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Existence and uniqueness for BSDEs with Lipschitz generators](../../bsde-exists-unique.md)

## Sources

- J. Zhang, "A numerical scheme for BSDEs", *The Annals of Applied Probability* 14(1):459–488, 2004, <https://doi.org/10.1214/aoap/1075828058>, Section 5: equations (5.1) and (5.2) (Zhang indexes the averaged value as $Z^{\pi,1}_{t_i}$ over $[t_i, t_{i+1}]$; this page writes the same quantity at the left end of each interval) and Definition 5.2. The convergence results (Theorems 3.1 and 5.3) are not stated here.
