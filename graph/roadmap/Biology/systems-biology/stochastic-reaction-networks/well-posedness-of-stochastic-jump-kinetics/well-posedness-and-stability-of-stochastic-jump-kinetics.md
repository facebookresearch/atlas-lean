# Well-posedness and stability of stochastic jump kinetics

**Setting.** A reaction network on $D$ species has $R$ reactions; reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ and changes the state by $-\mathbb{N}_r$, where $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix (sign convention as in the source). The copy-number process $X_t$ is the solution of the jump SDE driven by a Poisson random measure with state-dependent thinning,

$$dX_t = -\int_{[0,1]} \mathbb{N}\, \hat w(X_{t-}; z)\, \mathcal M(dt \times dz),$$

which is the pathwise version of the chemical master equation. Here, with $W_r(x) = \sum_{s\le r} w_s(x)$ and $W = W_R$, $\mathcal M$ is a counting measure on $[0,\infty) \times [0,1]$ with intensity $W(X_{t-})\,dt \times dz$ (arrival times with marks uniform on $[0,1]$), and $\hat w(x; z) = (\hat w_1, \dots, \hat w_R)(x;z)$ with $\hat w_r(x;z) = 1$ if $W_{r-1}(x) < zW(x) \le W_r(x)$ and $0$ otherwise, so that a mark selects reaction $r$ with probability $w_r(x)/W(x)$; write $F(x) = -\mathbb{N} w(x)$ for the drift of the reaction-rate ODE $\dot x = F(x)$. Fix a weight vector $l > 0$ with $\min_i l_i = 1$ and $\|x\|_l = l^{\mathsf T} x$.

**Assumptions.** For $x, y \in \mathbb{Z}_+^D$, with $A, B, \beta_1, L > 0$, $\beta_2 \ge 0$ and $\alpha, M, \mu$ of any sign:

1. *(bounded growth)* $-l^{\mathsf T}\mathbb{N} w(x) \le A + \alpha \|x\|_l$;
2. *(absolutely bounded growth)* $(-l^{\mathsf T}\mathbb{N})^2 w(x)/2 \le B + \beta_1 \|x\|_l + \beta_2\|x\|_l^2$ (square taken entrywise);
3. *(local Lipschitz)* $(\mathbf{1}^{\mathsf T}\mathbb{N}^2)\,|w(x) - w(y)| \le L(1 + \|x + y\|_1)\|x - y\|$;
4. *(one-sided Lipschitz)* $(x - y, F(x) - F(y)) \le (M + \mu\|x+y\|_1)\|x - y\|^2$.

**Theorem.**

1. *(Moments.)* Under 1–2, for every integer $p \ge 1$, $\mathbb{E}\|X_t\|_l^p \le (\|X_0\|_l^p + 1)e^{Ct} - 1$ with $C$ depending on the constants and $p$; under 1 alone, $\mathbb{E}\|X_t\|_l \le \|X_0\|_l e^{\alpha_+ t} + A(e^{\alpha_+ t} - 1)/\alpha_+$ with $\alpha_+ = \alpha \vee 0$, the last term read as its limit $At$ when $\alpha_+ = 0$ (the source's Proposition 4.2 prints the same quotient, which is $0/0$ for $\alpha \le 0$).
2. *(Existence.)* Let $p \ge 1$ be an integer. Under 1–2 with $\beta_2 = 0$, if $\|X_0\|_l^p$ is integrable then the solution satisfies $\mathbb{E}\sup_{0 \le t \le T}\|X_t\|_1^p < \infty$ for every $T < \infty$; if $\beta_2 > 0$ the same holds when $\|X_0\|_l^{p+1}$ is integrable.
3. *(Uniqueness.)* Under 1–4, two coupled paths with the same initial state coincide.
4. *(Ergodic moment bound.)* Under 1–2, for every integer $p \ge 1$, if $\alpha + \beta_2(p - 1) \le -\kappa_p < 0$ then $\mathbb{E}\|X_t\|_l^p$ stays bounded as $t \to \infty$.
5. *(Continuity in the propensities.)* Let $Y_t$ have the same initial state and perturbed propensities $w_\delta$ with $(\mathbf 1^{\mathsf T}\mathbb N^2)\,|w(x) - w_\delta(x)| \le \delta\,\|w(x)\|_1$ for all $x$ (as for rate coefficients $k_r \to k_r + \delta_r$ in elementary reactions), $w_\delta$ satisfying Assumptions 1–4 with the same constants, and let $X$ and $Y$ be *coupled* in the source's sense: driven by one counting measure whose thinning uses the minimal intensities $w_r(X_{t-}) \wedge w_{\delta,r}(Y_{t-})$ for the common jumps and the remainders for the separate jumps (Kurtz's coupled construction). Then $\mathbb{E}\|X_t - Y_t\|^2 \to 0$ as $\delta \to 0^+$, for every $t$; and with $\tau_P$ the first time $\|X_t + Y_t\|_1 > P$, $\mathbb{E}\|X_{t\wedge\tau_P} - Y_{t\wedge\tau_P}\|^2 \le \delta(e^{Ct} - 1)$ for a constant $C$ depending on $P$.

For elementary reactions the constants are explicit: linear propensities $w_r = q_r^{\mathsf T}x$ give $M$ equal to the Euclidean logarithmic norm of $-\mathbb{N}Q^{\mathsf T}$, and a quadratic propensity $w_r = x^{\mathsf T}Sx$ gives $M = 0$ and $\mu \le \|\mathbb{N}_r\|\,\|S\|$.

## Expansion

Polynomial propensities are not globally Lipschitz, so standard SDE theory does not apply; the assumptions replace global Lipschitz bounds by growth conditions in a conserved-mass-like norm $\|x\|_l$ and one-sided bounds that allow the dissipative nonlinearities typical of bimolecular chemistry. Moment bounds come from Dynkin's formula applied to $\|x\|_l^p$, and uniqueness and continuity come from a coupling in which both processes are driven by the same Poisson random measure, so that their difference only jumps when the thinned propensities disagree. Cubic propensities can violate assumption 2 even with zero drift: in the source's Example 4.2 ($3X \to X$, $3X \to 4X$, so bounded growth holds) the second moment explodes in finite time whenever $X_0 \ge 3$ (Proposition 4.1).

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Assumption 4.1, Propositions 3.5–3.6 and 4.2, Theorems 4.5 and 4.7–4.12, Corollary 4.11, Example 4.2 and Proposition 4.1.
