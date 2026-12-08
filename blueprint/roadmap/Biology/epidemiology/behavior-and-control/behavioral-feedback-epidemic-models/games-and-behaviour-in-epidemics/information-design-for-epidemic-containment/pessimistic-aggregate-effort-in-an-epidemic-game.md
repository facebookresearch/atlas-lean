# Pessimistic aggregate effort in an epidemic game

This page is about a public-goods epidemic game on a network, in which a government's signal shapes what individuals believe about the infection level. It asks how small the expected aggregate effort can be over Nash equilibria, and which equilibria reach that value.

**Setting.** Individuals are the vertices of a graph $G = (V,E)$, $|V| = n$, with neighbourhoods $N_k$ (the set of neighbours of $k$). Individual $k$ chooses a preventive effort $x_k \ge 0$ at marginal cost $c > 0$. It is safe with probability $b(\mathcal{E}_k(x);\iota)$, where $\mathcal{E}_k(x) = x_k + \sum_{j \in N_k} x_j$ is the effort in its closed neighbourhood and $\iota \in \{h,l\}$ is the unknown infection level, high or low. The function $b(\cdot;\iota)$ is increasing and strictly concave with $b(\cdot;h) < b(\cdot;l)$, and $b'$ is its derivative in effort.

A government commits to a signalling policy $\pi(\iota_S \mid \iota)$, which is the probability that it announces the level $\iota_S \in \{h,l\}$ when the level is $\iota$. Individuals update a prior $\mu_0$ by Bayes' rule to a posterior belief $\mu = \mu_\pi(h \mid \iota_S)$, the probability they give to the high level. They then play a Nash equilibrium of the public-goods game with expected utility $\mu\,b(\mathcal{E}_k;h) + (1-\mu)\,b(\mathcal{E}_k;l) - c\,x_k$. A Nash equilibrium is an effort profile in which each $x_k$ maximizes the expected utility of $k$, given the efforts of the others.

The **unilateral effort** $e^\ast(\mu)$ solves

$$\mu\, b'(e^\ast;h) + (1-\mu)\, b'(e^\ast;l) = c,$$

and $e^\ast_{\iota_S} = e^\ast(\mu_\pi(h \mid \iota_S))$ is the unilateral effort at the belief that the signal $\iota_S$ induces. $\mathbb{E}$ is the expectation over $\iota \sim \mu_0$ and $\iota_S \sim \pi(\cdot \mid \iota)$, with an equilibrium played after each signal, so $\mathbb{E}[e^\ast]$ is $\mathbb{E}[e^\ast_{\iota_S}]$. The aggregate effort of a profile $x$ is $\sum_{k \in V} x_k$.

In a distributed equilibrium, every individual exerts positive effort. $m(G)$ is a constant that depends only on $G$. When $A_G + I_n$ is invertible, $m(G)$ is the sum of the entries of $(A_G + I_n)^{-1}$, where $A_G$ is the adjacency matrix of $G$ and $I_n$ is the $n \times n$ identity matrix.

**Theorem.** The smallest expected aggregate effort over Nash equilibria equals $m(G)\,\mathbb{E}[e^\ast]$ for a graph constant $m(G)$, attained by distributed equilibria when they exist.

## Expansion

By the Bramoullé–Kranton correspondence, specialised equilibria of a public-goods game with concave benefit are exactly the maximal independent sets, each active player exerting $e^\ast$. This collapses the equilibrium objective to a graph constant times a function of the posterior, here $e^\ast(\mu)$.

## Sources

- Shraddha Pathak, Ankur A. Kulkarni, "A scalable Bayesian persuasion framework for epidemic containment on heterogeneous networks", Journal of Mathematical Economics 119 (2025), 103134, <https://doi.org/10.1016/j.jmateco.2025.103134>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2207.11578v1.
- Shraddha Pathak, Ankur A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment on Heterogeneous Networks", arXiv:2207.11578v1 (2022), Theorem 1, part 2, <https://doi.org/10.48550/arXiv.2207.11578>.
