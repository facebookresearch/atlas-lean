# No or full disclosure for aggregate effort

This page is about a government that signals the infection level to individuals who play a public-goods epidemic game on a network. It asks when a government that wants a large aggregate effort should reveal nothing, and when it should reveal everything.

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$ (the set of neighbours of $k$). Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$. It is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level, high or low. The function $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$. Its derivatives in effort are $b'$, $b''$ and $b'''$.

A government commits to a signalling policy $\pi(\iota_S \mid \iota)$, which is the probability that it announces the level $\iota_S \in \{h,l\}$ when the level is $\iota$. Individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$, the probability they give to the high level. An induced belief is a posterior $\mu \in [0,1]$ that a policy produces in this way. Individuals then play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. A Nash equilibrium is an effort profile in which each $x_k$ maximizes the expected utility of $k$, given the efforts of the others.

The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and is assumed increasing in $\mu$. Assume also $c < b'(0;l)$, so that even when individuals are certain that the infection level is low, they take some positive unilateral effort.

Let $\mathbb{E}$ be the expectation over $\iota \sim \mu_0$ and $\iota_S \sim \pi(\cdot \mid \iota)$. The aggregate-effort objective is $\mathbb{E}[\sum_{k \in V} x_k]$, where $x$ is the equilibrium played after each signal. The government picks $\pi$ in an optimistic (best equilibrium) or pessimistic (worst equilibrium) Stackelberg sense. A policy is optimal when it maximizes the objective, evaluated at the best equilibrium after each signal for an optimistic government and at the worst equilibrium for a pessimistic government.

Under **no disclosure**, the probability of each announcement is the same at both levels, $\pi(\iota_S \mid h) = \pi(\iota_S \mid l)$, so the posterior equals the prior. Under **full disclosure**, the announcement reveals the level, $\pi(h \mid h) = \pi(l \mid l) = 1$ (or both are $0$), so the posterior is $0$ or $1$.

For a function $Q$ of effort, its absolute risk aversion is $\mathcal{A}(Q) = -Q''/Q'$ and its prudence is $\mathcal{P}(Q) = -Q'''/Q''$. Let $\Delta b = b(\cdot;h) - b(\cdot;l)$ and

$$\mathcal{R}(b;\mu) = \mathcal{A}(\Delta b) - \tfrac{1}{2}\mathcal{P}(b).$$

Here $b = \mu\,b(\cdot;h) + (1-\mu)\,b(\cdot;l)$ and $\Delta b$ are the functions of effort entering this formula, and all of them are evaluated at $e^\ast(\mu)$.

**Theorem.** For the aggregate-effort objective (optimistic or pessimistic government), if $\mathcal{R} > 0$ for all induced beliefs then **no disclosure** is optimal, and if $\mathcal{R} < 0$ for all beliefs then **full disclosure** is optimal.

## Expansion

The equilibrium objective is a graph constant times a function of the posterior, here $e^\ast(\mu)$. So the government's problem becomes standard Bayesian persuasion: it chooses a distribution of posteriors with mean $\mu_0$, and the value is the concave envelope of the objective in $\mu$.

Differentiating the first-order condition twice gives ${e^\ast}''$ proportional to $b'''\,{e^\ast}' + 2(b''(\cdot;h) - b''(\cdot;l))$, and its sign is that of $-\mathcal{R}$. So $e^\ast$ is strictly concave when $\mathcal{R} > 0$, and the government keeps beliefs at the prior, that is, it says nothing. And $e^\ast$ is strictly convex when $\mathcal{R} < 0$, and the government spreads beliefs to the extremes, that is, it reveals everything.

Because the network enters only through $\alpha(G)$ or $m(G)$, the optimal signal is independent of the graph. This is what makes the framework scale to heterogeneous networks.

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Theorem 2, parts 1 and 2, <https://doi.org/10.48550/arXiv.2207.11578>.
