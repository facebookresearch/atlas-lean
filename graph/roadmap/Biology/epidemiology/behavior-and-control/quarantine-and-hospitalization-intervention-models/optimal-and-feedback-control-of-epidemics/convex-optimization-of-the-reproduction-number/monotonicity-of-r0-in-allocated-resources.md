# Monotonicity of R0 in allocated resources

This page asks how the basic reproduction number $R_0$ of a linearized compartmental epidemic model changes as more resources are allocated, when the resources slow new infections and speed the removal of existing ones.

**Setting.** The infected states $x \in \mathbb{R}^n$ of a compartmental epidemic model, linearized at a disease-free equilibrium, obey $\dot x = (F + V)x$. Here $F \ge 0$ collects new infections and $V = V_{od} - V_d$ is Metzler (nonnegative off-diagonal entries) and Hurwitz (all eigenvalues with negative real part), with $V_d \ge 0$ diagonal and $V_{od} \ge 0$ with zero diagonal. A monomial is a map $a\,z_1^{b_1}\cdots z_m^{b_m}$ of positive variables, with $a > 0$ and real $b_i$. A posynomial is a sum of monomials.

Let a resource vector $\theta \in \mathbb{R}^k$, $\theta \ge 0$, act on the parameters. Suppose that $F(\theta)$, $V_{od}(\theta)$, the cost $c(\theta)$ and the constraints $h(\theta) \le \mathbf{1}_q$ are entrywise posynomials, where $\mathbf{1}_q$ is the vector of $q$ ones. Suppose also that $V_d(\theta)$ is entrywise a monomial, that the feasible set $\{\theta \ge 0 : h(\theta) \le \mathbf{1}_q\}$ is bounded, and that $V_{od}(\theta) - V_d(\theta)$ is Hurwitz on it. On that set, $R_0(\theta) = \rho(-F(\theta)(V_{od}(\theta) - V_d(\theta))^{-1})$, where $\rho$ is the spectral radius. A matrix or scalar function of $\theta$ is nonincreasing (nondecreasing) in $\theta$ when $\theta' \ge \theta$ entrywise implies that its value at $\theta'$ is entrywise at most (at least) its value at $\theta$.

**Lemma.** If in addition $F(\theta)$ and $V_{od}(\theta)$ are nonincreasing and $V_d(\theta)$ is nondecreasing in $\theta$, then $R_0(\theta)$ is nonincreasing in $\theta$ on the feasible set.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kevin D. Smith, Francesco Bullo, "Convex Optimization of the Basic Reproduction Number", IEEE Transactions on Automatic Control (2022), 1–8, <https://doi.org/10.1109/tac.2022.3212012>. Published version of arXiv:2109.07643, cited next; locators there refer to the arXiv version.
- Kevin D. Smith, Francesco Bullo, *Convex Optimization of the Basic Reproduction Number*, arXiv 2021. Lemma 4 (Monotonicity). <https://doi.org/10.48550/arXiv.2109.07643>
