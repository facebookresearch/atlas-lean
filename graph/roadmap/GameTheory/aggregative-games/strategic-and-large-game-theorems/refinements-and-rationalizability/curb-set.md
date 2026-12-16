# CURB set

A CURB set is a product of pure-strategy subsets that is closed under rational behavior: whenever each player believes the others play within the set, every best reply of every player already lies in the set.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, and payoffs $u_i$ extended multilinearly to mixed strategies. For nonempty sets $X_i\subseteq S_i$ write $X=\prod_iX_i$ and let $\Theta(X_{-i})=\prod_{j\ne i}\Delta(X_j)$ be the opponents' independent mixed profiles supported in $X_{-i}=\prod_{j\ne i}X_j$. For a mixed profile $\sigma_{-i}$ of the opponents let $\beta_i(\sigma_{-i})=\arg\max_{s_i\in S_i}u_i(s_i,\sigma_{-i})$ be the set of pure best replies of player $i$.

**Definition (CURB set; Basu–Weibull 1991).** A product set $X=\prod_iX_i$ with every $X_i\subseteq S_i$ nonempty is closed under rational behavior (CURB) if

$$
\beta_i(\sigma_{-i})\subseteq X_i\quad\text{for every }i\in N\text{ and every }\sigma_{-i}\in\Theta(X_{-i}).
$$

A CURB set is minimal if no other CURB set is a proper subset of it, and tight if for every $i$ the best replies to beliefs in $\Theta(X_{-i})$ exhaust $X_i$, that is, $\bigcup_{\sigma_{-i}\in\Theta(X_{-i})}\beta_i(\sigma_{-i})=X_i$.

The full product $S$ is a CURB set. Beliefs are independent across opponents, as in Basu and Weibull; allowing correlated beliefs gives a different, larger closure requirement. For one-player games the minimal CURB set is the set of optimal actions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Basu, K., and Weibull, J. W. (1991). Strategy subsets closed under rational behavior. Economics Letters 36, 141-146](https://doi.org/10.1016/0165-1765(91)90179-o)
