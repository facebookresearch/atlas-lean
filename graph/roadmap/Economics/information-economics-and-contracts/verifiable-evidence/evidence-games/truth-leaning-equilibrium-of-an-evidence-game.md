# Truth-leaning equilibrium of an evidence game

Consider the game $\Gamma$ and the notation of [Equilibrium of an evidence game](equilibrium-of-an-evidence-game.md). A perturbation $\varepsilon$ specifies a bonus $\varepsilon_t>0$ and a minimum probability $0<\varepsilon_{t\mid t}\le 1$ for each type $t\in T$. In $\Gamma^\varepsilon$, type $t$ earns the bonus in addition to the reward for sending $t$ and must send $t$ with probability at least $\varepsilon_{t\mid t}$.

A pair $(\sigma,\rho)$ is an equilibrium of $\Gamma^\varepsilon$ if and only if both conditions hold:

- For each $t$, the distribution $\sigma(\cdot\mid t)$ maximizes the expression below over all probability distributions $\tau$ on $T$ supported in $L(t)$ with $\tau(t)\ge\varepsilon_{t\mid t}$, and itself meets these constraints.

    $$
    \sum_{s\in T}\tau(s)\bigl(\rho(s)+\varepsilon_t\mathbf 1_{\{s=t\}}\bigr).
    $$

- For every message $s$, the principal sets $\rho(s)=v(q(s))$, the peak for the posterior after $s$.

An equilibrium $(\sigma,\rho)$ of $\Gamma$ is truth-leaning if and only if there are perturbations $\varepsilon^n$ and equilibria $(\sigma^n,\rho^n)$ of $\Gamma^{\varepsilon^n}$ such that every bonus and minimum probability tends to zero and $(\sigma^n,\rho^n)$ converges coordinatewise to $(\sigma,\rho)$.

## Sources

- S. Hart, I. Kremer and M. Perry, *Evidence Games: Truth and Commitment*, American Economic Review 107(3) (2017), 690–713, [Sections III.C–D, pp. 699–700, and Appendix A, p. 706](https://math.huji.ac.il/~hart/papers/st-ne-aer.pdf), for the perturbations, best replies and limit. The upper bound $\varepsilon_{t\mid t}\le 1$ makes the feasibility requirement explicit.
