# Upper limit of the logarithmic regret from threshold pull-count bounds

Let $\nu$ be a stochastic $k$-armed bandit with $k \ge 1$ arms and finite means $\mu_i$, given as
points $p_i$ of $[0, 1]$ with $\mu_i = p_i$ and $0 < p_i < 1$ for every arm $i$, and let $q$ be the
point of $[0, 1]$ equal to the largest mean $\mu^* = \max_i \mu_i$. Let $d(x, y)$ be the binary
relative entropy in nats, `InformationTheory.binaryRelativeEntropy`, an extended real number, and
$d(x, y)_{\mathbb{R}}$ its real value (`EReal.toReal`). Let $\pi$ be a policy, $T_i(T)$ the number
of rounds among the first $T$ in which arm $i$ is chosen, $\mathbb{E}$ the expectation under the
canonical bandit model and $R_T$ the regret over $T$ rounds. Suppose that for every arm $i$ with
$\mu_i < \mu^*$ and all $x, y \in [0, 1]$ with $\mu_i < x < y < \mu^*$ there is a real constant
$C$ such that $\mathbb{E}[T_i(T)] \le C + \log T / d(x, y)_{\mathbb{R}}$ for every horizon
$T \ge 1$. Then the sequence $R_T / \log T$, indexed by the horizons $T \in \mathbb{N}$ with
$\log 0 = 0$ and $a / 0 = 0$, is eventually bounded above and eventually bounded below, and its
upper limit in $\mathbb{R}$ satisfies

$$\limsup_{T \to \infty} R_T / \log T \le \sum_i (\mu^* - \mu_i) / d(p_i, q)_{\mathbb{R}},$$

an arm with $\mu_i = \mu^*$ adding $0$ to the sum.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, Theorem 1.1 (p. A:5) and, in its proof (Section 2.1, pp. A:8–A:12), the thresholds $\mu_i < x_i < y_i < \mu_1$ (Definition 2.4, p. A:7), the term $L_i(T) = \ln T / d(x_i, y_i)$ (Lemma 2.12, p. A:10), inequality (7) (p. A:11) and the choice of thresholds after it (p. A:12). The source states, for Thompson Sampling with Beta priors and a unique optimal arm $1$ (Section 1.3, p. A:4), a bound of the hypothesis's form on $\mathbb{E}[k_i(T)]$, where $k_i(T)$ is the number of plays of arm $i$ before round $T$ (Definition 2.2, p. A:7), and, for each fixed $\varepsilon \in (0, 1)$, the regret bound $(1 + \varepsilon) \sum_{i = 2}^N \Delta_i \ln T / d(\mu_i, \mu_1) + O(N / \varepsilon^2)$; the source does not state the upper limit form, nor the implication for an arbitrary policy or for several optimal arms.
