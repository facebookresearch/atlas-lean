# Basu-Weibull existence of minimal CURB sets

Basu and Weibull show that every finite game has a minimal set closed under rational behavior, that minimal CURB sets are tight and contain the support of a Nash equilibrium, and that strict equilibria are minimal CURB sets.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. CURB sets are nonempty product sets $X=\prod_iX_i$ of pure strategies containing every pure best reply to every independent belief supported in $X$; tightness means these best replies exhaust $X$.

**Theorem (Basu–Weibull 1991).** Every finite game has a minimal CURB set. Every minimal CURB set $X$ is tight and contains the support of some Nash equilibrium $\sigma$ of $G$:

$$
\operatorname{supp}\sigma_i\subseteq X_i\quad\text{for all }i\in N.
$$

If $s$ is a strict Nash equilibrium, then $\{s\}=\prod_i\{s_i\}$ is a minimal CURB set.

Existence holds because $S$ is CURB and there are finitely many product sets. If $X$ is CURB, the set of best replies to beliefs in $X$ is again CURB, so minimality forces tightness. A Nash equilibrium of the game restricted to $X$ is an equilibrium of $G$, because all best replies to it lie in $X$. A strict equilibrium's unique best replies make the singleton CURB, and singletons are minimal.

## Depends on

- [CURB set](curb-set.md)

## Proof depends on

None.

## Sources

- [Basu, K., and Weibull, J. W. (1991). Strategy subsets closed under rational behavior. Economics Letters 36, 141-146](https://doi.org/10.1016/0165-1765(91)90179-o)
