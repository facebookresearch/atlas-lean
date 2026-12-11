# The Bayesian probit identifies preference and similarity from binary choices

*Setting.* Let $\mathcal A \ne \emptyset$ be a set of options. A *choice problem* is a pair $(N, M)$ of disjoint finite subsets of $\mathcal A$ with $N \ne \emptyset$ (the options that may be chosen) and $M$ possibly empty (phantom options, presented but not available). A *stochastic choice function* assigns to each choice problem and $i \in N$ a number $P(i, N, M) \ge 0$ with $\sum_{i \in N} P(i, N, M) = 1$; write $P(i, \{i, j\}) = P(i, \{i, j\}, \emptyset)$. A pair $\{i, j\}$ is *easier to compare* than $\{k, \ell\}$ if $|P(i, \{i, j\}) - .5| > |P(k, \{k, \ell\}) - .5|$. Option $i$ is *revealed preferred* to $j$, $i \succ j$, if $P(i, \{i, j\}) > .5$, and $i \succsim j$ if not $j \succ i$. The pair $\{i, j\}$ is *revealed more similar* than $\{k, \ell\}$ if $\{i, j\}$ is easier to compare than $\{k, \ell\}$ and $k \succsim i \succ j \succsim \ell$ with $\succsim$ transitive.

The *Bayesian probit* $P_{\mu, \sigma, p}$ has a utility function $\mu : \mathcal A \to \mathbb R$, a correlation function $\sigma$ with $\sigma_{ij} = \sigma_{ji}$, $\sigma_{ii} = 1$ and $\det(\sigma_{ij})_{i,j \in F} > 0$ for every finite $F \subseteq \mathcal A$, and a precision $p > 0$. In a choice problem $(N, M)$ the decision maker observes signals $X_i = \mu_i + \varepsilon_i$, $i \in N \cup M$, where the errors are jointly Gaussian with $\mathbb E[\varepsilon_i] = 0$, variance $1/p$ and $\mathrm{Corr}(\varepsilon_i, \varepsilon_j) = \sigma_{ij}$; she treats the utilities of the options as independent draws from the standard Gaussian prior, updates by Bayes' rule, and chooses the option of $N$ with the highest posterior mean:

$$P_{\mu, \sigma, p}(i, N, M) = \mathbb P\big\{ \mathbb E[\mu_i - \mu_j \mid (X_k)_{k \in N \cup M}] \ge 0 \text{ for all } j \in N \big\}.$$

**Theorem.** Let $P = P_{\mu, \sigma, p}$ be a Bayesian probit with $p > 0$. Then (i) option $i$ is revealed preferred to $j$ if and only if $\mu_i > \mu_j$; and (ii) the pair $\{i, j\}$ is revealed more similar than $\{k, \ell\}$ only if $\sigma_{ij} > \sigma_{k\ell}$.

## Depends on

None beyond the definitions on this page.

## Sources

- P. Natenzon, "Random choice and learning", *Journal of Political Economy* 127(1) (2019), 419–457, <https://doi.org/10.1086/700762>, Section IV (choice problems with phantom options, stochastic choice functions, easier to compare, revealed preference, revealed similarity), Section V (the Bayesian probit and formula (2); the standard Gaussian prior, justified by Proposition 1) and Proposition 2. 429–431.
