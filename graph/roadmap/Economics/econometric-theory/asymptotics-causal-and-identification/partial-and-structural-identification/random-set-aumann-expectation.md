# Random closed sets, selections and Aumann expectation

A random closed set is a set-valued random element, its selections are the random vectors lying in it almost surely, and its Aumann expectation is the closure of the set of means of integrable selections, described by the expected support function.

**Setting.** A probability space $(\Omega,\mathcal F,\Pr)$ and $\mathbb{R}^d$ with unit sphere $\mathbb{S}^{d-1}$. For $A\subseteq\mathbb{R}^d$ the support function is $h(A,u)=\sup_{a\in A}u'a$.

**Definition (Random closed set and selections).** A map $Q$ from $\Omega$ to the closed subsets of $\mathbb{R}^d$ is a random closed set if $\{\omega:Q(\omega)\cap K\neq\emptyset\}\in\mathcal F$ for every compact $K$. A selection is a random vector $q$ with $q\in Q$ almost surely; $\mathrm{Sel}^1(Q)$ denotes the integrable selections. $Q$ is integrably bounded if $\mathbb{E}[\sup_{q\in Q}\|q\|]<\infty$.

**Definition (Aumann expectation).** For nonempty integrably bounded $Q$,

$$
\mathbb{E}[Q]=\operatorname{cl}\{\mathbb{E}[q]:\ q\in\mathrm{Sel}^1(Q)\}.
$$

**Properties.** If $Q$ is nonempty and integrably bounded, then $h(\mathbb{E}[Q],u)=\mathbb{E}[h(Q,u)]$ for all $u\in\mathbb{S}^{d-1}$. If moreover the space is nonatomic, $\mathbb{E}[Q]$ is convex and compact, so $b\in\mathbb{E}[Q]$ if and only if $u'b\le\mathbb{E}[h(Q,u)]$ for all $u\in\mathbb{S}^{d-1}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Molchanov, Theory of Random Sets, Springer (2005), the standard reference for these definitions.
- [A. Beresteanu, I. Molchanov and F. Molinari, Sharp Identification Regions in Models With Convex Moment Predictions, Econometrica 79 (2011), 1785-1821](https://doi.org/10.3982/ecta8680)
- [Related record: A stochastic order for random vectors and random sets based on the Aumann expectation, Statistics and Probability Letters 63 (2003), 295-305](https://doi.org/10.1016/s0167-7152(03)00094-4)
