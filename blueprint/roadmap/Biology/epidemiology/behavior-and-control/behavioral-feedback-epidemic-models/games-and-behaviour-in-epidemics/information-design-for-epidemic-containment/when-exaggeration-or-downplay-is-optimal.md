# When exaggeration or downplay is optimal

This page is about a government that signals the infection level to individuals who play a public-goods epidemic game on a network. It asks when a government that wants a large aggregate effort should use a policy that overstates or understates the infection level.

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$ (the set of neighbours of $k$). Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$. It is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level, high or low. The function $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$. Its derivatives in effort are $b'$, $b''$ and $b'''$.

A government commits to a signalling policy $\pi(\iota_S \mid \iota)$, which is the probability that it announces the level $\iota_S \in \{h,l\}$ when the level is $\iota$. Individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$, the probability they give to the high level. They then play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. A Nash equilibrium is an effort profile in which each $x_k$ maximizes the expected utility of $k$, given the efforts of the others.

The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and is assumed increasing in $\mu$. Assume also $c < b'(0;l)$, so that even when individuals are certain that the infection level is low, they take some positive unilateral effort.

Let $\mathbb{E}$ be the expectation over $\iota \sim \mu_0$ and $\iota_S \sim \pi(\cdot \mid \iota)$. The aggregate-effort objective is $\mathbb{E}[\sum_{k \in V} x_k]$, where $x$ is the equilibrium played after each signal. The government picks $\pi$ in an optimistic (best equilibrium) or pessimistic (worst equilibrium) Stackelberg sense. A policy is optimal when it maximizes the objective, evaluated at the best equilibrium after each signal for an optimistic government and at the worst equilibrium for a pessimistic government.

Exaggerating the infection level means a policy with $\pi(h \mid h) = 1$: the government always announces $h$ when the level is high, and when the level is low it announces $h$ with any probability $1 - \pi(l \mid l) \in [0,1]$. Downplaying the infection level means a policy with $\pi(l \mid l) = 1$: the government always announces $l$ when the level is low, and when the level is high it announces $l$ with any probability $1 - \pi(h \mid h) \in [0,1]$. These are the source's lines $p_h = 1$ and $p_l = 1$ of policies. So each class includes, as boundary cases, full disclosure ($\pi(h \mid h) = \pi(l \mid l) = 1$) and a no-disclosure policy that always announces the same level ($\pi(l \mid l) = 0$ for exaggeration, $\pi(h \mid h) = 0$ for downplay).

For a function $Q$ of effort, its absolute risk aversion is $\mathcal{A}(Q) = -Q''/Q'$ and its prudence is $\mathcal{P}(Q) = -Q'''/Q''$. Let $\Delta b = b(\cdot;h) - b(\cdot;l)$ and

$$\mathcal{R}(b;\mu) = \mathcal{A}(\Delta b) - \tfrac{1}{2}\mathcal{P}(b).$$

Here $b = \mu\,b(\cdot;h) + (1-\mu)\,b(\cdot;l)$ and $\Delta b$ are the functions of effort entering this formula, and all of them are evaluated at $e^\ast(\mu)$. The sign of $\mathcal{R}$ changes once from negative to positive as $\mu$ increases when, for some belief $\mu_e$, $\mathcal{R} < 0$ for all $\mu < \mu_e$ and $\mathcal{R} > 0$ for all $\mu > \mu_e$. It changes once from positive to negative when, for some belief $\mu_d$, $\mathcal{R} > 0$ for all $\mu < \mu_d$ and $\mathcal{R} < 0$ for all $\mu > \mu_d$.

**Theorem.** Consider the aggregate-effort objective, for an optimistic or a pessimistic government. If the sign of $\mathcal{R}$ changes once from negative to positive (positive to negative) as $\mu$ increases, exaggerating (downplaying) the infection level is optimal.

## Expansion

The equilibrium objective is a graph constant times a function of the posterior, here $e^\ast(\mu)$. So the government's problem becomes standard Bayesian persuasion: it chooses a distribution of posteriors with mean $\mu_0$, and the value is the concave envelope of the objective in $\mu$.

Differentiating the first-order condition twice gives ${e^\ast}''$ proportional to $b'''\,{e^\ast}' + 2(b''(\cdot;h) - b''(\cdot;l))$, and its sign is that of $-\mathcal{R}$. Because the network enters only through $\alpha(G)$ or $m(G)$, the optimal signal is independent of the graph. This is what makes the framework scale to heterogeneous networks.

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Theorem 3, parts 1 and 2, <https://doi.org/10.48550/arXiv.2207.11578>.
