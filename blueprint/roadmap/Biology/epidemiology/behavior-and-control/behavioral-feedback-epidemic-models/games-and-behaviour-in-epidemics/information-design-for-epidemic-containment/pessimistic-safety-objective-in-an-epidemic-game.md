# Pessimistic safety objective in an epidemic game

This page is about a public-goods epidemic game on a network, in which a government's signal shapes what individuals believe about the infection level. It asks what value the probability that a random individual is safe takes when the worst Nash equilibrium is played.

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$ (the set of neighbours of $k$). Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$. It is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level, high or low. The function $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$, and $b'$ is its derivative in effort.

A government commits to a signalling policy $\pi(\iota_S \mid \iota)$, which is the probability that it announces the level $\iota_S \in \{h,l\}$ when the level is $\iota$. Individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$, the probability they give to the high level. They then play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. A Nash equilibrium is an effort profile in which each $x_k$ maximizes the expected utility of $k$, given the efforts of the others.

The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and $e^\ast_{\iota_S} = e^\ast(\mu_\pi(h \mid \iota_S))$ is the unilateral effort at the belief that the signal $\iota_S$ induces. $\mathbb{E}$ is the expectation over $\iota \sim \mu_0$ and $\iota_S \sim \pi(\cdot \mid \iota)$, with an equilibrium played after each signal. In $b(e^\ast_{\iota_S};\iota)$, the effort is the one induced by the signal and the level is the true one.

The objective "probability that a random individual is safe" is $\mathbb{E}[\frac{1}{n}\sum_{k \in V} b(\mathcal{E}_k(x);\iota)]$, where $x$ is the equilibrium played after each signal. Its worst equilibrium value is its smallest value over the Nash equilibria played after each signal.

**Theorem.** For the objective "probability that a random individual is safe", if a distributed equilibrium (one in which every individual exerts positive effort) exists, the worst equilibrium value is $\mathbb{E}[b(e^\ast_{\iota_S};\iota)]$, attained by the distributed equilibria.

## Expansion

This collapses the equilibrium objective to a function of the posterior, here $b(e^\ast(\mu))$.

Derived here, not stated in the source: every equilibrium has $\mathcal{E}_k \ge e^\ast$ for every $k$. So the worst value of the safety objective is $\mathbb{E}[b(e^\ast_{\iota_S};\iota)]$ exactly when some nonnegative profile has every closed-neighbourhood effort equal to $e^\ast$, because such a profile is an equilibrium. A distributed equilibrium is one such profile.

On the bull graph, a triangle $\{a, b, c\}$ with a pendant vertex $d$ at $a$ and $e$ at $b$, no such profile exists. The equations $\mathcal{E}_k(x) = e^\ast$ for $k = c, a, b$ force $x_d = x_e = 0$. Those for $k = d, e$ then force $x_a = x_b = e^\ast$, and the one for $k = c$ gives $x_c = -e^\ast < 0$.

The equilibria of the bull graph are the specialised ones on $\{a, e\}$, $\{b, d\}$ and $\{c, d, e\}$. Their closed-neighbourhood efforts exceed $e^\ast$ at one, one and two vertices, where they equal $2e^\ast$. So the worst equilibrium value of the safety objective is $\mathbb{E}\big[\tfrac45\, b(e^\ast_{\iota_S};\iota) + \tfrac15\, b(2e^\ast_{\iota_S};\iota)\big]$, which is larger than $\mathbb{E}[b(e^\ast_{\iota_S};\iota)]$.

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Theorem 1, part 3, <https://doi.org/10.48550/arXiv.2207.11578>.
