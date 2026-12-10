# Characterization of log-likelihood-ratio information costs

*Setting.* Let $\Theta$ be a finite set of states. An *experiment* $\mu = (S, (\mu_i)_{i \in \Theta})$ is a measurable space $(S, \Sigma)$ of signal realizations with a probability measure $\mu_i$ on it for each state $i$, the measures being mutually absolutely continuous. Write $\ell_{ij} = \log(d\mu_i/d\mu_j)$ for the log-likelihood ratios, and let $\mathcal E$ be the class of experiments whose log-likelihood ratios have finite moments:

$$\int_S \big|\prod_{k \ne i} \ell_{ik}^{\alpha_k}\big|\, d\mu_i < \infty$$

for every state $i$ and every $\alpha \in \mathbb N^\Theta$. An *information cost function* is a map $C : \mathcal E \to [0, \infty)$. Consider the axioms:

1. *Blackwell invariance*: Blackwell-equivalent experiments have the same cost (the Blackwell order compares the distributions of posteriors under the uniform prior by integrals of convex functions on the simplex).
2. *Additivity*: $C(\mu \otimes \nu) = C(\mu) + C(\nu)$, where $\mu \otimes \nu = (S \times T, (\mu_i \times \nu_i))$ observes independent realizations of $\mu = (S, (\mu_i))$ and $\nu = (T, (\nu_i))$.
3. *Dilution linearity*: $C(\alpha \cdot \mu) = \alpha\, C(\mu)$ for every $\alpha \in [0, 1]$, where $\alpha \cdot \mu = (S \cup \{o\}, (\nu_i))$ with a new point $o \notin S$, $\nu_i(E) = \alpha\,\mu_i(E)$ for measurable $E \subseteq S$ and $\nu_i(\{o\}) = 1 - \alpha$.
4. *Continuity*: for some integer $N \ge 1$, $C$ is uniformly continuous for the pseudometric

    $$d_N(\mu, \nu) = \max_i d_{tv}(\bar\mu_i, \bar\nu_i) + \max_i \max_{\alpha \in \{0, \dots, N\}^{\Theta}} |M_i^\mu(\alpha) - M_i^\nu(\alpha)|,$$

    where $\bar\mu_i$ is the law of the vector $(\ell_{jk})_{j,k}$ under $\mu_i$, $d_{tv}$ is total variation distance, and

    $$M_i^\mu(\alpha) = \int_S \big|\prod_{k \ne i} \ell_{ik}^{\alpha_k}\big|\, d\mu_i$$

    (the source writes $\{0, \dots, N\}^n$ with $n = |\Theta|$; the page indexes by $\Theta$).

**Theorem.** An information cost function $C$ satisfies Axioms 1–4 if and only if there are numbers $\beta_{ij} \ge 0$, one for each ordered pair of distinct states, such that for every experiment $\mu = (S, (\mu_i)) \in \mathcal E$

$$C(\mu) = \sum_{i \ne j} \beta_{ij} \int_S \log\frac{d\mu_i}{d\mu_j}\, d\mu_i = \sum_{i \ne j} \beta_{ij}\, D_{\mathrm{KL}}(\mu_i \,\|\, \mu_j).$$

The coefficients $(\beta_{ij})$ are unique given $C$. Such a $C$ is called an LLR cost.

## Depends on

None beyond the definitions on this page.

## Sources

- L. Pomatto, P. Strack and O. Tamuz, "The cost of information: the case of constant marginal costs", *American Economic Review* 113(5) (2023), 1360–1393, <https://doi.org/10.1257/aer.20190185>, Section I (experiments, the class of experiments with finite log-likelihood-ratio moments, Axioms 1–4 and the pseudometric $d_N$) and Section II, Theorem 1 with equation (3).
