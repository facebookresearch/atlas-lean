# Multiple-catastrophe consumption model and willingness to pay

Fix a growth rate $g$, a rate of time preference $\delta$ and a coefficient of relative risk aversion $\eta > 1$. There are $N$ types of catastrophe. Type $i$ arrives as an independent Poisson process $Q_i(t)$ with rate $\lambda_i \ge 0$, and its $n$-th arrival lowers log consumption permanently by a random amount $\varphi_{i,n}$, the $\varphi_{i,n}$ being i.i.d. in $n$ and independent across types. Log consumption, normalized by $C_0 = 1$, is

$$
c_t = \log C_t = g t - \sum_{i=1}^{N} \sum_{n=1}^{Q_i(t)} \varphi_{i,n},
$$

a Lévy process with cumulant-generating function $\log \mathbb{E}\, C_t^{\theta} = t\,\kappa(\theta)$, where

$$
\kappa(\theta) = g\theta + \sum_{i=1}^{N} \lambda_i \left( \mathbb{E}\, e^{-\theta \varphi_i} - 1 \right).
$$

Welfare is $\mathbb{E} \int_0^\infty e^{-\delta t} C_t^{1-\eta}/(1-\eta)\, dt = \dfrac{1}{(1-\eta)(\delta - \kappa(1-\eta))}$, finite exactly when $\delta - \kappa(1-\eta) > 0$, which is assumed. For a set $S \subseteq \{1, \dots, N\}$ of types, $\kappa^{(S)}$ denotes the cumulant-generating function with $\lambda_i = 0$ for every $i \in S$ (the catastrophes in $S$ eliminated), and $\kappa^{(i)} = \kappa^{(\{i\})}$.

The *willingness to pay* $w_S \in [0,1)$ to eliminate the types in $S$ is the permanent fraction of consumption whose sacrifice, combined with eliminating them, leaves welfare unchanged:

$$
(1 - w_S)^{1-\eta} = \frac{\delta - \kappa^{(S)}(1-\eta)}{\delta - \kappa(1-\eta)},
$$

and $w_i = w_{\{i\}}$. The *cost* of eliminating type $i$ is a permanent consumption tax $\tau_i \in [0,1)$; eliminating all types in $S$ multiplies consumption by $\prod_{i \in S} (1 - \tau_i)$ forever. The utility-based benefit and cost of type $i$ are

$$
B_i = (1 - w_i)^{1-\eta} - 1, \qquad K_i = (1 - \tau_i)^{1-\eta} - 1,
$$

nonnegative, increasing in $w_i$ and $\tau_i$, with $K_i > B_i$ exactly when $\tau_i > w_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. W. R. Martin and R. S. Pindyck, "Averting catastrophes: the strange economics of Scylla and Charybdis", *American Economic Review* 105(10):2947–2985, 2015, <https://doi.org/10.1257/aer.20140806>; author's final accepted version (LSE Research Online), Section II (consumption process (5), cumulant-generating function (6), welfare (7) and its finiteness condition, standing assumption $\eta > 1$) and Section III (process (9), CGF (10), willingness to pay (11), costs as permanent consumption taxes and definitions (15)).
