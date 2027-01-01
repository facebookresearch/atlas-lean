# FTAP for unbounded processes via sigma-martingale measures

For an arbitrary, possibly unbounded, vector semimartingale of discounted prices, no free lunch with vanishing risk holds exactly when some equivalent probability makes the price process a sigma-martingale. Without local boundedness, equivalent local martingale measures need not exist.

**Setting.** Let $S$ be an $\mathbb{R}^d$-valued semimartingale on $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ satisfying the usual conditions, with [admissible strategies](admissible-self-financing-strategy.md), the condition [NFLVR](no-free-lunch-with-vanishing-risk.md), and the set $\mathcal{M}^e_\sigma(S)$ of [equivalent sigma-martingale measures](equivalent-martingale-measure.md).

**Theorem (Delbaen and Schachermayer 1998).** The process $S$ satisfies NFLVR if and only if

$$
\mathcal{M}^e_\sigma(S)\neq\emptyset.
$$

For every $Q\in\mathcal{M}^e_\sigma(S)$ and every admissible $H$, the gains process $H\cdot S$ is a $Q$-local martingale bounded below, hence a $Q$-supermartingale. If $S$ is locally bounded, $\mathcal{M}^e_\sigma(S)=\mathcal{M}^e_{\mathrm{loc}}(S)$, which recovers the locally bounded fundamental theorem.

## Expansion

- Necessity: for $Q\in\mathcal{M}^e_\sigma(S)$ and admissible $H$, the Ansel-Stricker lemma makes $H\cdot S$ a $Q$-supermartingale, so $E_Q[f]\le0$ on $\overline{C}$, excluding a free lunch with vanishing risk.
- Closure: under NFLVR, convex-combination (Komlos-type) arguments show that $C$ is weak-star closed in $L^\infty$.
- Separation: the Kreps-Yan theorem then yields an equivalent measure $Q$ with $E_Q[f]\le0$ for all $f\in C$.
- Sigma-martingale step: use the theorem of Delbaen and Schachermayer that an equivalent separating measure can be approximated by equivalent sigma-martingale measures. The separating measure itself need not be one. For example, let $S$ make a single jump at a fixed time, with trivial information before it, and let the jump be integrable, bounded below and unbounded above, take both signs and have a negative mean under $P$. Then the holding at the jump is a constant, and it is admissible only if it is not negative. So $P$ separates, but it is not a sigma-martingale measure. (With more information before the jump, a predictable short position can be admissible, scaled down to a bound for the jump that is known in advance.) Do not assume predictably rescaling the jumps makes the process locally bounded.

## Depends on

- [No free lunch with vanishing risk](no-free-lunch-with-vanishing-risk.md)
- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Proof depends on

- [No free lunch with vanishing risk](no-free-lunch-with-vanishing-risk.md)
- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)
- [Admissible self-financing trading strategy](admissible-self-financing-strategy.md)

## Sources

- [Delbaen and Schachermayer, The fundamental theorem of asset pricing for unbounded stochastic processes (1998)](https://doi.org/10.1007/s002080050220)
