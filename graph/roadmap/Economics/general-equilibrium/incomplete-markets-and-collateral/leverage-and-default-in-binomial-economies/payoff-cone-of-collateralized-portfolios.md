# Payoff cone of collateralized portfolios

In a binomial two-period collateral economy, an investor holds the asset and buys or sells debt contracts backed by it. This page asks which date-1 payoffs such a portfolio can have when every contract it sells is backed by a unit of the asset it holds.

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes. Here $d_U$ and $d_D$ are the payoffs of one unit of the asset in states $U$ and $D$ at date $1$. $J$ is the finite set of available debt contracts, each named by its promise: contract $j \in J$ promises $j \ge 0$ units of consumption at date $1$ and is backed by one unit of the asset, so it delivers $\min\{j, d_s\}$ in state $s$. Then the max min contract is $j^* = d_D$, the largest promise delivered in full in both states. Suppose that $j^* \in J$.

For an asset holding $y \ge 0$ and contract trades $\varphi \in \mathbb{R}^J$, where $\varphi_j > 0$ sells $\varphi_j$ units of contract $j$ and $\varphi_j < 0$ buys $|\varphi_j|$ units:

- the *payoff* of the portfolio $(y, \varphi)$ is

    $$w(y, \varphi) = y\,(d_U, d_D) - \sum_{j \in J} \varphi_j\, \delta(j), \qquad \delta(j) = \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr),$$

    a finite sum since $J$ is finite;

- it is *collateralized* if $\sum_{j \in J} \max\{0, \varphi_j\} \le y$.

**Lemma.** Every collateralized portfolio has a payoff $w$ with $w_U \ge w_D \ge 0$. Equivalently, $w$ lies in the cone spanned by $(d_U - j^*, 0)$ and $(j^*, j^*)$.

**Proof.** Let $\sigma = \sum_j \max\{0, \varphi_j\} \le y$. Then

$$w(y, \varphi) = (y - \sigma)\,(d_U, d_D) + \sum_{\varphi_j > 0} \varphi_j \bigl((d_U, d_D) - \delta(j)\bigr) + \sum_{\varphi_j < 0} |\varphi_j|\, \delta(j).$$

Each of the three kinds of vectors has first coordinate at least its second, and second coordinate nonnegative:

- The vector $(d_U, d_D)$: immediate.
- The vector $\delta(j)$: immediate, since $j \ge 0$ and $d_D < d_U$.
- The vector $(d_U, d_D) - \delta(j)$: it equals $(d_U - j, d_D - j)$ if $0 \le j \le d_D$, $(d_U - j, 0)$ if $d_D < j \le d_U$, and $(0, 0)$ if $j > d_U$.

Nonnegative combinations keep both properties. The cone spanned by $(d_U - j^*, 0)$ and $(j^*, j^*)$ is exactly $\{w : w_U \ge w_D \ge 0\}$. ∎

This is the source's Payoff Cone Lemma, step 1 of its proof of the Binomial No-Default Theorem.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.2.1, the proof of the Binomial No-Default Theorem, step 1 (Payoff Cone Lemma), pp. 2204–2206.
