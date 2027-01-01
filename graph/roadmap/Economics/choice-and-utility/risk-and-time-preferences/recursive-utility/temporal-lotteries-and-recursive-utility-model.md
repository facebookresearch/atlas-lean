# Temporal lotteries and the recursive utility model

Temporal lotteries describe risky consumption paths in which uncertainty resolves over time, so that a preference can distinguish when, and not only whether, a risk is resolved.

**Setting (finite horizon).** Fix an integer $T \ge 1$ and, for $t = 0, \dots, T$, a nonempty compact Polish space $Z_t$ of period-$t$ payoffs (for example, a compact metric space). For a compact Polish space $Y$ let $\mathcal{M}(Y)$ be the set of Borel probability measures on $Y$ with the topology of weak convergence, metrized by the Prohorov metric; it is again a compact Polish space, and it is convex under mixing of measures. Define recursively

$$D_T = \mathcal{M}(Z_T), \qquad D_t = \mathcal{M}(Z_t \times D_{t+1}) \quad (t = T-1, \dots, 0),$$

each of which is a compact Polish space. An element of $D_t$ is a *temporal lottery* from period $t$ on: for $t \lt T$ it draws the period-$t$ payoff $z \in Z_t$ jointly with a continuation lottery $d \in D_{t+1}$, which is resolved at period $t+1$, and for $t = T$ it draws only the payoff. For $t \lt T$, $z \in Z_t$ and $d \in D_{t+1}$, $\delta_{(z,d)} \in D_t$ denotes the point mass at $(z, d)$. For a bounded Borel function $U_t$ on $Z_t \times D_{t+1}$ (on $Z_T$ when $t = T$) and $p \in D_t$, write $E_p[U_t] = \int U_t\,dp$.

**Definition (recursive expected utility representation).** A family of relations $\succsim_t$ on $D_t$, $t = 0, \dots, T$, has a *recursive expected utility representation* if there are a continuous function $U_T\colon Z_T \to \mathbb{R}$ and, for $t \lt T$, continuous functions $u_t\colon Z_t \times \mathbb{R} \to \mathbb{R}$, strictly increasing in their second argument, such that, defining recursively

$$U_t(z, d) = u_t\big(z, E_d[U_{t+1}]\big) \qquad (t \lt T,\ z \in Z_t,\ d \in D_{t+1}),$$

for every $t$ and all $p, q \in D_t$

$$p \succsim_t q \iff E_p[U_t] \ge E_q[U_t].$$

Each $U_t$ is then bounded and continuous, and $I_{t+1} = \{E_d[U_{t+1}] : d \in D_{t+1}\}$ is a compact interval, the set of continuation utilities that are relevant for $u_t$.

**Setting (infinite horizon).** For a metric space $Y$, $\mathcal{M}(Y)$ again denotes the Borel probability measures on $Y$ with the topology of weak convergence, and $\mathbb{R}_+^{\infty}$ is the space of deterministic consumption streams $(c_0, c_1, \dots)$ with the product topology. Let $D_1 = \mathbb{R}_+ \times \mathcal{M}(\mathbb{R}_+^{\infty})$ and $D_t = \mathbb{R}_+ \times \mathcal{M}(D_{t-1})$ for $t \ge 2$: an element of $D_t$ is a temporal lottery whose uncertainty is all resolved by period $t$, written as a current consumption and a lottery over what follows. Moving to period $t$ all uncertainty that $d_{t+1} \in D_{t+1}$ resolves at period $t$ or later gives a continuous map $g_t\colon D_{t+1} \to D_t$, and the space of *infinite-horizon temporal lotteries* is the inverse limit

$$D = \{(d_1, d_2, \dots) : d_t \in D_t \text{ and } d_t = g_t(d_{t+1}) \text{ for all } t \ge 1\}$$

with the product topology. For $1 \le b \lt \infty$ and $l > 0$ let $Y(b; l) = \{(c_0, c_1, \dots) \in \mathbb{R}_+^{\infty} : \sup_t c_t / b^t \le l\}$, and let $Y(\infty; l) = \mathbb{R}_+^{\infty}$. Writing $d_1 = (c_0, m_1)$ for the first component of $d \in D$, where $m_1$ is the distribution of future consumption, the *consumption space* with growth bound $b \in [1, \infty]$ is

$$D(b) = \Big\{d \in D : m_1 \in \bigcup_{l > 0} \mathcal{M}\big(Y(b; l)\big)\Big\}, \qquad D(b; l) = \{d \in D : m_1 \in \mathcal{M}(Y(b; l))\}.$$

For $b = \infty$ the growth bound is vacuous: $Y(\infty; l) = \mathbb{R}_+^{\infty}$, so $D(\infty; l) = D(\infty) = D$ for every $l \gt 0$. The upper semicontinuity results for recursive utility on these spaces concern only the subspaces $D(b; l)$ with a finite growth bound $1 \le b \lt \infty$ and a level $l \gt 0$. The bound in $D(b; l)$ constrains only the distribution $m_1$ of future consumption, not the current consumption $c_0$, which can be any $c_0 \ge 0$ (for example together with the future that consumes zero in every period). For $k \gt 0$ the *slice* $D(b; l; k) = \{d \in D(b; l) : c_0 \le k\}$ also bounds current consumption.

The space $D$ is a separable metric space homeomorphic to $\mathbb{R}_+ \times \mathcal{M}(D)$, and $D(b)$ is a separable metric space homeomorphic to $\mathbb{R}_+ \times \hat{\mathcal{M}}(D(b))$, where $\hat{\mathcal{M}}(D(b)) \subseteq \mathcal{M}(D(b))$ consists of the continuation lotteries whose induced distribution of future consumption lies in $\bigcup_{l > 0} \mathcal{M}(Y(b; l))$. Through this homeomorphism an element of $D(b)$ is a pair $(c, m)$ of a deterministic current consumption $c \ge 0$ and a continuation lottery $m$, which is resolved in the next period and selects the temporal lottery faced from then on.

## Depends on

- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Sources

- David M. Kreps and Evan L. Porteus, *Temporal Resolution of Uncertainty and Dynamic Choice Theory*, *Econometrica* 46(1):185–200, 1978, [doi:10.2307/1913656](https://doi.org/10.2307/1913656), Section 1 (compact Polish payoff spaces, Borel probability measures with the Prohorov metric and Lemma 1, pp. 187–188; mixtures, p. 189), Section 3 (Lemma 4 and Theorem 1, pp. 191–192, the recursive representation), Section 4 (temporal lotteries, pp. 193–194) and Section 6 (Corollary 4, p. 199, the payoff-history-independent form).
- Larry G. Epstein and Stanley E. Zin, *Substitution, Risk Aversion, and the Temporal Behavior of Consumption and Asset Returns: A Theoretical Framework*, *Econometrica* 57(4):937–969, 1989, [doi:10.2307/1913778](https://doi.org/10.2307/1913778), Section 2 (the sets $Y(b; l)$ and the consumption spaces $D(b)$ and $D(b; l)$, pp. 940–941; the spaces $D_t$, the maps $g_t$ and the inverse limit $D$, pp. 942–943; Theorem 2.1, p. 943; Theorem 2.2, p. 944) and Appendix 1 (proofs of Theorems 2.1 and 2.2, pp. 961–962); read in the copy on the first author's web page, [people.bu.edu/lepstein/files-research/EZ1989.pdf](https://people.bu.edu/lepstein/files-research/EZ1989.pdf).
