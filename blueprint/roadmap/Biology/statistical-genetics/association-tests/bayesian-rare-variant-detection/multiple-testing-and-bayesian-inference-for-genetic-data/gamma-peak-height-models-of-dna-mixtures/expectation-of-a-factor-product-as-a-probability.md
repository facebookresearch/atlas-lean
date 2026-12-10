# Expectation of a factor product as a probability

This page is about a discrete Bayesian network and a product of nonnegative local factors of its variables. It asks how the expectation of such a product relates to the probability of an event on binary auxiliary children added to the network.

**Setting.** Let $X=(X_v)_{v\in V}$ be discrete random variables whose joint law is a Bayesian network. For $B\subseteq V$ write $X_B=(X_v)_{v\in B}$, and write $x_B$ for its states. Let $h(x)=\prod_{B\in\mathcal B}h_B(x_B)$ for a family $\mathcal B$ of subsets of $V$ and nonnegative functions $h_B$. For each $B\in\mathcal B$ pick a constant $k_B\ge\max_{x_B}h_B(x_B)$, for example the maximum itself, and add a binary child $Y^B$ of the nodes $X_B$ with

$$
P(Y^B=1\mid X=x)=P(Y^B=1\mid X_B=x_B)=h_B(x_B)/k_B ,
$$

the $Y^B$ being conditionally independent given $X$. Adding children creates no directed cycle, so the extended network represents the joint law of $(X,Y)$, where $Y=(Y^B)_{B\in\mathcal B}$. Here $E$ and $P$ denote expectation and probability under this joint law.

**Proposition (expectation as probability).** For every $\mathcal B'\subseteq\mathcal B$,

$$
E\Big[\prod_{B\in\mathcal B'}h_B(X_B)\Big]=P\Big(\bigcap_{B\in\mathcal B'}\{Y^B=1\}\Big)\prod_{B\in\mathcal B'}k_B .
$$

## Depends on

- [Bayesian network](../../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/bayesian-networks/bayes-net.md)

## Proof depends on

None.

## Expansion

The identity is the tower property: $E[\prod_Bh_B(X_B)]=E[\prod_Bk_BP(Y^B=1\mid X)]$, and conditional independence turns the product of conditional probabilities into $P(\bigcap_B\{Y^B=1\}\mid X)$.

## Sources

- T. Graversen, S. Lauritzen, "Computational aspects of DNA mixture analysis", *Statistics and Computing* 25 (2015), 527–541, <https://doi.org/10.1007/s11222-014-9451-7>; preprint arXiv:1307.4956 (2013), Section 3.1, Proposition 1, <https://doi.org/10.48550/arXiv.1307.4956>.
