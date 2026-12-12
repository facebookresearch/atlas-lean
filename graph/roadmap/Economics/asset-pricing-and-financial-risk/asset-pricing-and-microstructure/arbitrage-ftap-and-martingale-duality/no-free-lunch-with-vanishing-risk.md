# No free lunch with vanishing risk

A no-arbitrage condition for semimartingale markets: admissible trading cannot produce terminal gains whose downside vanishes uniformly while the gains converge to a nonnegative, nontrivial limit. It is the condition equivalent to the existence of an equivalent sigma-martingale measure.

**Setting.** Let $S$ be an $\mathbb{R}^d$-valued semimartingale of discounted prices on a filtered probability space $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ satisfying the usual conditions. For an [admissible self-financing strategy](admissible-self-financing-strategy.md) $H$ write $(H\cdot S)_T$ for its terminal gain, and set

$$
K=\{(H\cdot S)_T:\ H\text{ admissible}\},\qquad C=(K-L^0_+)\cap L^\infty,
$$

where $L^0_+$ is the cone of almost surely nonnegative random variables. Thus $C$ is the set of bounded claims that can be superreplicated from zero initial capital.

**Definition (NFLVR).** The market satisfies no free lunch with vanishing risk if

$$
\overline{C}\cap L^\infty_+=\{0\},
$$

where $\overline{C}$ is the closure of $C$ in the norm of $L^\infty(\Omega,\mathcal{F}_T,P)$. Equivalently, there is no sequence of admissible $H^n$ with $\|((H^n\cdot S)_T)^-\|_\infty\to0$ and $(H^n\cdot S)_T\to f$ almost surely for some $f\ge0$ with $P(f>0)>0$.

**Conventions.** NFLVR is equivalent to the conjunction of no arbitrage, $C\cap L^\infty_+=\{0\}$, and no unbounded profit with bounded risk, meaning that $\{(H\cdot S)_T: H\text{ is }1\text{-admissible}\}$ is bounded in probability. It depends on $P$ only through its null sets.

## Depends on

- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Proof depends on

- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Sources

- [Delbaen and Schachermayer, The fundamental theorem of asset pricing for unbounded stochastic processes (1998)](https://doi.org/10.1007/s002080050220)
- [Harrison and Pliska, Martingales and stochastic integrals in the theory of continuous trading (1981)](https://doi.org/10.1016/0304-4149(81)90026-0)
