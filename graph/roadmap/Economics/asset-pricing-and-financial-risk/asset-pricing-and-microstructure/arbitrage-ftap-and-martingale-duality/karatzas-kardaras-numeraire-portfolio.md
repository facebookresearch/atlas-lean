# NUPBR iff existence of the numeraire portfolio

In a semimartingale market with convex portfolio constraints, no unbounded profit with bounded risk holds exactly when a numeraire portfolio exists: a strictly positive wealth process relative to which every other admissible wealth process is a supermartingale.

**Setting.** Positive discounted prices satisfy $dS^i_t=S^i_{t-}\,dR^i_t$ for an $\mathbb{R}^d$-valued semimartingale $R$ on $[0,T]$. Let $\mathfrak{C}$ be a closed convex constraint set containing all the null-investment directions of $R$ (in the sense of its predictable characteristics), as in the constraint hypothesis of Karatzas–Kardaras. A portfolio is a predictable $R$-integrable $\pi$ with $\pi_t\in\mathfrak{C}$ and $\pi_t^\top\Delta R_t>-1$, with wealth $X^\pi=\mathcal{E}(\pi\cdot R)>0$ from initial capital $1$, a positive-wealth form of an [admissible self-financing strategy](admissible-self-financing-strategy.md). Let $\mathcal{X}$ be the set of these wealth processes. No unbounded profit with bounded risk (NUPBR) means that $\{X_T: X\in\mathcal{X}\}$ is bounded in probability. A numeraire portfolio is $\rho$ with $X^\rho\in\mathcal{X}$ such that

$$
\frac{X^\pi}{X^\rho}\ \text{is a }P\text{-supermartingale for every portfolio }\pi.
$$

**Theorem (Karatzas and Kardaras 2007).** NUPBR holds if and only if a numeraire portfolio exists; its wealth process is then unique, and $1/X^\rho$ is a strictly positive supermartingale deflator. Without constraints, [NFLVR](no-free-lunch-with-vanishing-risk.md) holds if and only if NUPBR and no arbitrage both hold.

## Expansion

- Express the drift of $X^\pi/X^\rho$ through the predictable characteristics $(b,c,\nu)$ of $R$; the supermartingale property is a pointwise first-order condition. Where the log moments are finite, it is the first-order condition for the concave growth rate $g(\pi)=\pi^\top b-\frac12\pi^\top c\pi+\int(\log(1+\pi^\top x)-\pi^\top x\mathbf{1}_{|x|\le1})\,\nu(dx)$.
- Where the log moments are finite, maximize $g$ pointwise over $\mathfrak{C}$ with a measurable selection to obtain a candidate $\rho$. In general work with the first-order condition itself, since $g$ can be infinite: if a one-step return loses one half with probability $1/2$ and otherwise has a gain with infinite expected logarithm, the feasible fractions are bounded, but every positive one has infinite expected log growth.
- Show NUPBR fails exactly when the pointwise problem is unbounded along immediate arbitrage directions or $\rho$ is not $R$-integrable; otherwise verify the supermartingale property with the Ito formula for ratios.

## Depends on

- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)
- [No free lunch with vanishing risk](no-free-lunch-with-vanishing-risk.md)

## Proof depends on

- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Sources

- [Karatzas and Kardaras, The numeraire portfolio in semimartingale financial models (2007)](https://doi.org/10.1007/s00780-007-0047-3)
