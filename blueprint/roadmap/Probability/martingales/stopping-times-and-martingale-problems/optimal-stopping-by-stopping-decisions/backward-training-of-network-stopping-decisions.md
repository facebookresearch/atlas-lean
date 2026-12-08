# Backward training of network stopping decisions

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), fix a depth $I \ge 2$ and widths $q_1, \dots, q_{I-1}$, and for a parameter $\theta$ let

$$
F_\theta = \psi \circ a_I \circ \phi_{q_{I-1}} \circ a_{I-1} \circ \cdots \circ \phi_{q_1} \circ a_1 : \mathbb{R}^d \to (0, 1),
$$

with the affine maps $a_i$ and rectified linear units $\phi_j$ of a
[network decision](network-stopping-decisions.md) $f_\theta$ and the logistic function $\psi(y) = 1/(1 + e^{-y})$. Since $\psi(y) \ge 1/2$ exactly when $y \ge 0$, $f_\theta = \mathbf 1_{\{F_\theta \ge 1/2\}}$: the *soft
decision* $F_\theta$ is a stopping probability and $f_\theta$ the corresponding hard decision.

The *backward training algorithm* takes as input simulated paths $x^k = (x^k_0, \dots, x^k_N) \in (\mathbb{R}^d)^{N+1}$, $k = 1, \dots, K$, and an optimization routine that returns a parameter
for a real function of $\theta$, and proceeds as follows.

1. *Initialization.* Choose $\theta_N$ with $f_{\theta_N} \equiv 1$ (for instance all coefficients zero) and set $l^k_N = N$ for every $k$.
2. *Update, for $n = N - 1, N - 2, \dots, 0$.* Given $\theta_{n+1}, \dots, \theta_N$ and the dates $l^k_{n+1} \in \{n + 1, \dots, N\}$, form the empirical reward

    $$
    R_n(\theta) = \frac1K\sum_{k=1}^K\bigl(g(n, x^k_n)F_\theta(x^k_n) + g(l^k_{n+1}, x^k_{l^k_{n+1}})(1 - F_\theta(x^k_n))\bigr),
    $$

    let $\theta_n$ be the parameter the routine returns for maximizing $R_n$, and set $l^k_n = n$ if $f_{\theta_n}(x^k_n) = 1$ and $l^k_n = l^k_{n+1}$ otherwise.

3. *Output.* The parameters $\Theta = (\theta_0, \dots, \theta_{N-1})$ and the stopping time $\tau^\Theta$ they build with $\theta_N$.

If $X_0$ is a deterministic point $x_0$, step 2 runs for $n \ge 1$ only, and the initial decision is the constant $f_0 = 1$ if $g(0, x_0) \ge \hat C$ and $f_0 = 0$ otherwise, where
$\hat C = \frac1K\sum_k g(l^k_1, x^k_{l^k_1})$ estimates the reward of continuing with the trained later decisions.

By induction on $n$ downward, $l^k_n$ is the value along the $k$-th path of the stopping time $\tau_n$ built from $f_{\theta_n}, \dots, f_{\theta_N}$, so $R_n(\theta)$ is the average over the
paths of the reward of stopping at date $n$ with probability $F_\theta$ and otherwise following the later trained decisions; $R_n$ is continuous in $\theta$. No guarantee is
attached to the output: no convergence result for the optimization step or for the trained parameters is stated here, and the
[near-optimality of network stopping times](network-stopping-times-are-nearly-optimal.md) states only that suitable parameters exist.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Neural-network stopping decisions approximate optimal decisions](network-stopping-decisions.md)

## Proof depends on

None. The description of $l^k_n$ and $R_n$ follows from the steps by induction on $n$ downward, and $R_n$ is continuous because $F_\theta(x)$ is continuous in $\theta$.

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Section 2.2 (the soft decision $F^\theta$), Section 2.3 ((15) and the training procedure, with mini-batch stochastic gradient ascent, Xavier initialization, batch normalization and Adam updates in the examples) and Remark 6. Read in the publisher's published version.
