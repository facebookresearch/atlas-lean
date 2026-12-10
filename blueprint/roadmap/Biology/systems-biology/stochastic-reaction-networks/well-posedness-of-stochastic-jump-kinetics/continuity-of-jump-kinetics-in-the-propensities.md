# Continuity of jump kinetics in the propensities

This page asks how the copy-number process of a stochastic reaction network reacts to small perturbations of its propensities, such as changes of the rate coefficients. It compares the original and perturbed processes when they are driven by the same noise.

**Setting.** A reaction network on $D$ species has $R$ reactions. Reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ (vectors of $D$ nonnegative integers) and changes the state by $-\mathbb{N}_r$. Here $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix, $\mathbb{N}_r$ is its $r$-th column, and $w(x) = (w_1(x), \dots, w_R(x))^{\mathsf T}$. The copy-number process $X_t$, $t \ge 0$, is the solution of the jump SDE driven by a Poisson random measure with state-dependent thinning,

$$dX_t = -\int_{[0,1]} \mathbb{N}\, \hat w(X_{t-}; z)\, \mathcal M(dt \times dz),$$

which is the pathwise version of the chemical master equation. Here $X_{t-}$ is the value of the process just before any jump at time $t$. Let $W_r(x) = \sum_{s\le r} w_s(x)$, $W_0 = 0$ and $W = W_R$. Then $\mathcal M$ is a counting measure on $[0,\infty) \times [0,1]$ with intensity $W(X_{t-})\,dt \times dz$ (arrival times with marks uniform on $[0,1]$). Also $\hat w(x; z) = (\hat w_1, \dots, \hat w_R)(x;z)$, where $\hat w_r(x;z) = 1$ if $W_{r-1}(x) < zW(x) \le W_r(x)$ and $0$ otherwise, so a mark selects reaction $r$ with probability $w_r(x)/W(x)$. Write $F(x) = -\mathbb{N} w(x)$ for the drift of the reaction-rate ODE $\dot x = F(x)$. Fix a weight vector $l$ with all entries positive and $\min_i l_i = 1$, and write $\|x\|_l = l^{\mathsf T} x$. Write $\|x\|_1 = \sum_i |x_i|$, $\|x\|$ for the Euclidean norm and $(x, y)$ for the Euclidean inner product. $\mathbf{1}$ is the all-ones vector, and squares such as $\mathbb{N}^2$ and absolute values of vectors are taken entrywise. $\mathbb{E}$ denotes expectation.

**Assumptions.** For $x, y \in \mathbb{Z}_+^D$, with $A, B, \beta_1, L > 0$, $\beta_2 \ge 0$ and $\alpha, M, \mu$ of any sign:

1. *(bounded growth)* $-l^{\mathsf T}\mathbb{N} w(x) \le A + \alpha \|x\|_l$;
2. *(absolutely bounded growth)* $(-l^{\mathsf T}\mathbb{N})^2 w(x)/2 \le B + \beta_1 \|x\|_l + \beta_2\|x\|_l^2$ (square taken entrywise);
3. *(local Lipschitz)* $(\mathbf{1}^{\mathsf T}\mathbb{N}^2)\,|w(x) - w(y)| \le L(1 + \|x + y\|_1)\|x - y\|$;
4. *(one-sided Lipschitz)* $(x - y, F(x) - F(y)) \le (M + \mu\|x+y\|_1)\|x - y\|^2$.

**Perturbation and coupling.** A perturbed propensity vector is $w_\delta(x) = (w_{\delta,1}(x), \dots, w_{\delta,R}(x))^{\mathsf T}$, and $\delta \ge 0$ is a number that measures the size of the total perturbation. In elementary reactions each propensity $w_r$ depends linearly on a rate coefficient $k_r$. There, $w_{\delta,r}$ is $w_r$ with $k_r$ changed to $k_r + \delta_r$, where $\delta_r$ is the change of the $r$-th coefficient. $Y_t$, $t \ge 0$, is a copy-number process with propensities $w_\delta$, and $Y_{t-}$ is its value just before any jump at time $t$. The remainder intensities are $|w_r(X_{t-}) - w_{\delta,r}(Y_{t-})|$, and $a \wedge b$ is the minimum of $a$ and $b$. For $P > 0$ and a random time $\tau_P$, $X_{t\wedge\tau_P}$ and $Y_{t\wedge\tau_P}$ are the values of the two processes at time $t \wedge \tau_P = \min(t, \tau_P)$.

**Theorem.** Let $Y_t$ have the same initial state and perturbed propensities $w_\delta$ with $(\mathbf 1^{\mathsf T}\mathbb N^2)\,|w(x) - w_\delta(x)| \le \delta\,\|w(x)\|_1$ for all $x$ (as for rate coefficients $k_r \to k_r + \delta_r$ in elementary reactions), with $w_\delta$ satisfying Assumptions 1–4 with the same constants. Let $X$ and $Y$ be *coupled*: driven by one counting measure whose thinning uses the minimal intensities $w_r(X_{t-}) \wedge w_{\delta,r}(Y_{t-})$ for the common jumps and the remainders for the separate jumps (Kurtz's coupled construction). Then $\mathbb{E}\|X_t - Y_t\|^2 \to 0$ as $\delta \to 0^+$, for every $t$; and with $\tau_P$ the first time $\|X_t + Y_t\|_1 > P$, $\mathbb{E}\|X_{t\wedge\tau_P} - Y_{t\wedge\tau_P}\|^2 \le \delta(e^{Ct} - 1)$ for a constant $C$ depending on $P$.

## Expansion

Continuity comes from a coupling in which the same Poisson random measure drives both processes, so their difference only jumps when the thinned propensities disagree.

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Section 4, Theorem (Continuity) and its proof.
