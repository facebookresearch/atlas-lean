# Radner equilibrium with differential information

Radner showed that an exchange economy in which each agent's state-contingent trades must be measurable with respect to her own information has a competitive equilibrium under standard convexity and continuity, now called a Walrasian expectations equilibrium.

**Setting.** The state space $\Omega$ is finite with prior $\mu(\omega)>0$ for all $\omega$. There are finitely many agents $i\in I$ and $L$ commodities. Agent $i$ has an information partition $\mathcal{F}_i$ of $\Omega$, an $\mathcal{F}_i$-measurable endowment $e_i:\Omega\to\mathbb{R}^L_{++}$, and ex ante utility $V_i(x)=\sum_\omega\mu(\omega)u_i(\omega,x(\omega))$ with each $u_i(\omega,\cdot)$ continuous, concave and strictly increasing on $\mathbb{R}^L_+$. Her consumption set is $X_i=\{x:\Omega\to\mathbb{R}^L_+\ \text{that are }\mathcal{F}_i\text{-measurable}\}$.

**Definition (Walrasian expectations equilibrium).** State-contingent prices $p:\Omega\to\mathbb{R}^L_+$, not identically zero, and $x_i\in X_i$ such that each $x_i$ maximizes $V_i$ on

$$
B_i(p)=\Big\{y\in X_i:\sum_{\omega\in\Omega}p(\omega)\cdot y(\omega)\le\sum_{\omega\in\Omega}p(\omega)\cdot e_i(\omega)\Big\},
$$

and $\sum_i x_i(\omega)\le\sum_i e_i(\omega)$ for every $\omega\in\Omega$.

**Theorem (Radner 1968).** A Walrasian expectations equilibrium exists.

## Expansion

- Identify the economy with an Arrow-Debreu economy in $\mathbb{R}^{L\Omega}$ whose consumption sets are the closed convex cones $X_i$ of measurable plans.
- Each $e_i$ lies in the relative interior of $X_i$ and $V_i$ is continuous, concave and strictly increasing within $X_i$.
- Truncate to a compact feasible region and apply a Debreu-Gale-Nikaido fixed-point argument on normalized state-contingent prices.
- Use the interiority of endowments to rule out zero-income agents and pass from quasi-equilibrium to equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- Radner, R. (1968). [Competitive equilibrium under uncertainty, *Econometrica* 36, 31-58](https://doi.org/10.2307/1909602).
