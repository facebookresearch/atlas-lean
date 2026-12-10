# No or full disclosure for pessimistic safety

This page is about a government that signals the infection level to individuals who play a public-goods epidemic game on a network. It asks when a pessimistic government that wants a random individual to be safe should reveal nothing, and when it should reveal everything.

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$ (the set of neighbours of $k$). Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$. It is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level, high or low. The function $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$. Its derivatives in effort are $b'$, $b''$ and $b'''$.

A government commits to a signalling policy $\pi(\iota_S \mid \iota)$, which is the probability that it announces the level $\iota_S \in \{h,l\}$ when the level is $\iota$. Individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$, the probability they give to the high level. An induced belief is a posterior $\mu \in [0,1]$ that a policy produces in this way. Individuals then play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. A Nash equilibrium is an effort profile in which each $x_k$ maximizes the expected utility of $k$, given the efforts of the others. In a distributed equilibrium, every individual exerts positive effort.

The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and is assumed increasing in $\mu$. Assume also $c < b'(0;l)$, so that even when individuals are certain that the infection level is low, they take some positive unilateral effort.

Let $\mathbb{E}$ be the expectation over $\iota \sim \mu_0$ and $\iota_S \sim \pi(\cdot \mid \iota)$. The safety objective is $\mathbb{E}[\frac{1}{n}\sum_{k \in V} b(\mathcal{E}_k(x);\iota)]$, the probability that a random individual is safe, where $x$ is the equilibrium played after each signal. A pessimistic government picks $\pi$ in a pessimistic Stackelberg sense: a policy is optimal when it maximizes the objective evaluated at the worst equilibrium after each signal. The pessimistic safety objective is the safety objective evaluated in this way.

Under **no disclosure**, the probability of each announcement is the same at both levels, $\pi(\iota_S \mid h) = \pi(\iota_S \mid l)$, so the posterior equals the prior. Under **full disclosure**, the announcement reveals the level, $\pi(h \mid h) = \pi(l \mid l) = 1$ (or both are $0$), so the posterior is $0$ or $1$.

For a function $Q$ of effort, its absolute risk aversion is $\mathcal{A}(Q) = -Q''/Q'$ and its prudence is $\mathcal{P}(Q) = -Q'''/Q''$. Let $\Delta b = b(\cdot;h) - b(\cdot;l)$ and

$$\tilde{\mathcal{R}}(b;\mu) = \mathcal{A}(\Delta b) - \tfrac{1}{2}\big(\mathcal{P}(b) + \mathcal{A}(b)\big).$$

Here $b = \mu\,b(\cdot;h) + (1-\mu)\,b(\cdot;l)$ and $\Delta b$ are the functions of effort entering this formula, and all of them are evaluated at $e^\ast(\mu)$.

**Theorem.** Consider a pessimistic government. Then for the pessimistic safety objective, when a distributed equilibrium exists, if $\tilde{\mathcal{R}} > 0$ for all induced beliefs then **no disclosure** is optimal, and if $\tilde{\mathcal{R}} < 0$ for all beliefs then **full disclosure** is optimal.

## Expansion

The equilibrium objective is a function of the posterior, here $b(e^\ast(\mu))$. So the government's problem becomes standard Bayesian persuasion: it chooses a distribution of posteriors with mean $\mu_0$, and the value is the concave envelope of the objective in $\mu$.

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Theorem 2, part 3, <https://doi.org/10.48550/arXiv.2207.11578>.
