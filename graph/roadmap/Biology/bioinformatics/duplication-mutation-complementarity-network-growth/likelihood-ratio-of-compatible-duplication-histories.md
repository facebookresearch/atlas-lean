# Likelihood ratio of compatible duplication histories in the DMC model

Let $G$ be a finite simple graph and $\Gamma$ a duplication forest of $G$: a forest of full binary trees whose leaves are the nodes of $G$, each once. A node sequence $\theta = (v_1,\dots,v_n)$ is *compatible* with $\Gamma$ if each $v_t$ lies in a cherry of the forest $\Gamma^\theta_t$ obtained from $\Gamma^\theta_n = \Gamma$ by successively merging $v_n, v_{n-1},\dots$ into their cherry siblings, until every tree is a single node; the sibling of $v_t$ is its anchor $u_t$. A compatible $\theta$ determines a history $G^\theta_n = G, G^\theta_{n-1},\dots,G^\theta_0$: $G^\theta_{t-1}$ is obtained from $G^\theta_t$ by merging $v_t$ into $u_t$, joining $u_t$ to every other neighbor of $v_t$ and deleting $v_t$, and $G^\theta_0$ is the *seed graph* of the history. For each step let $\delta(v_t) \in \{0,1\}$ indicate whether $v_t$ and $u_t$ are adjacent in $G^\theta_t$, let $\alpha(v_t)$ be the number of other nodes adjacent to both of them and $\beta(v_t)$ the number of other nodes adjacent to exactly one of them, and write $\delta(\theta), \alpha(\theta), \beta(\theta)$ for the sums over $t$ (the complementarity, extension and loss numbers). For real numbers $p$ and $p_c$, let $L(\theta)$ be the product over the steps of the weights $p_c$ or $1 - p_c$, as $v_t$ and $u_t$ are adjacent or not, times $p$ for each other node adjacent to both, $(1-p)/2$ for each other node adjacent to exactly one, and $1$ for every other node:

$$L(\theta) = \prod_{t=1}^{n} p_c^{\delta(v_t)}(1-p_c)^{1-\delta(v_t)}\,p^{\alpha(v_t)}\Big(\frac{1-p}{2}\Big)^{\beta(v_t)}.$$

Let $C(\theta) = p_c^{\delta(\theta)}(1-p_c)^{n-\delta(\theta)}p^{\alpha(\theta)}$.

**Theorem.** Let $\theta_1,\theta_2$ be compatible with $\Gamma$. Then:

**1.** the seed graphs $G^{\theta_1}_0$ and $G^{\theta_2}_0$ are isomorphic;

**2.** $\delta(\theta_1) = \delta(\theta_2)$ and $\alpha(\theta_1) = \alpha(\theta_2)$, so that $C(\theta_1) = C(\theta_2)$;

**3.** $L(\theta_1)\,\big(\frac{1-p}{2}\big)^{\beta(\theta_2)} = L(\theta_2)\,\big(\frac{1-p}{2}\big)^{\beta(\theta_1)}$;

**4.** if $0 \le p < 1$ and $C(\theta_1)$ is positive, then

$$\frac{L(\theta_1)}{L(\theta_2)} = \Big(\frac{1-p}{2}\Big)^{\beta(\theta_1) - \beta(\theta_2)},$$

and $\theta_1$ maximizes $L$ among the sequences compatible with $\Gamma$ if and only if it minimizes $\beta$ among them.

## Remarks

In the source (Li, Choi, Wu and Zhang, Section 2), the DMC model is the following.

**Duplication–mutation with complementarity (DMC) model.** With parameters $p, p_c \in [0,1]$, a protein interaction network $G_t$ is obtained from $G_{t-1}$ by: (1) *duplication*: choose an anchor node $u_t$ uniformly and add a duplicate $v_t$ joined to every neighbor of $u_t$; (2) *mutation*: for each neighbor $w$ of $u_t$, pick one of the edges $(u_t,w)$, $(v_t,w)$ with probability $1/2$ each and delete it with probability $1-p$; (3) *complementarity*: join $u_t$ and $v_t$ with probability $p_c$.

A growth history of $G$ is a sequence $(G_0,\dots,G_n = G)$ of single DMC steps; its duplication forest $\Gamma$ records the paralog relationships (Section 2.3). The likelihood of a compatible $\theta$ is $L(\theta \mid G,\Gamma,\mathcal M) = \prod_{i=1}^{n} \Pr\big(G^\theta_i \mid G^\theta_{i-1},\Gamma,\mathcal M\big)$, the probability of each step under the model using the anchor $u_i$ that $\theta$ and $\Gamma$ specify (Section 2.5), so it does not include the probability of choosing the anchor. For $p, p_c \in [0,1]$, the product $L(\theta)$ of the statement is the likelihood of $\theta$ conditioned on its anchors in the source's model; outside $[0,1]$ its weights need not be probabilities. Lemma 1, Theorem 1 and Theorem 2 (Section 2.6) are items 1, 2 and the ratio of item 4, and Problem 3 (Section 2.7) is the reduction of the most probable history to the smallest loss number, independently of $p$ and $p_c$. The proof of Theorem 2 (Appendix) writes the probability of the $i$-th step as $p_c^{\delta(v_i)}p^{\alpha(v_i)}q^{\beta(v_i)}$ with $q = (1-p)/2$: it omits the factor $1 - p_c$ of a step whose anchor and duplicate stay unjoined, which over the history is $(1-p_c)^{n-\delta(\theta)}$, the same for all compatible sequences by Theorem 1, and so cancels in the ratio; a likelihood that also counted the uniform choice of the anchors would gain a factor that depends only on the sizes of the graphs, the same for all compatible sequences, which cancels too. The hypotheses of item 4 are implicit in Theorem 2: its ratio divides by $L(\theta_2)$ and raises $(1-p)/2$ to an integer that may be negative, which for $p, p_c \in [0,1]$ needs $p < 1$ and a positive $L(\theta_2) = C(\theta_2)\,\big(\frac{1-p}{2}\big)^{\beta(\theta_2)}$, that is a positive $C(\theta_1)$; and $0 \le p$ is the model's.

## Expansion

Given the anchor, the one-step probability factorizes over neighbors: a shared neighbor survives both mutations with probability $p$, a neighbor kept by exactly one of the two nodes has probability $(1-p)/2$, and the anchor–duplicate edge contributes $p_c$ or $1-p_c$; uniform anchor choice contributes a factor depending only on graph sizes, which are the same for all compatible sequences. The complementarity number is invariant by induction on the cherries of $\Gamma$: replacing one cherry $\{u, v\}$ by a new leaf turns each compatible sequence into one compatible with the smaller forest, and changes the complementarity numbers of any two compatible sequences by the same amount. Each backward step removes $\delta(v_t) + \alpha(v_t)$ edges, so $\delta(\theta) + \alpha(\theta) = |E(G)| - |E(G^\theta_0)|$, which is the same for all compatible sequences as their seed graphs are isomorphic; hence the extension number is invariant too (Appendix, proof of Theorem 1). Only the loss factors $((1-p)/2)^{\beta}$ remain in the ratio, reducing history inference to a combinatorial minimization of $\beta(\theta)$.

## Sources

- Si Li, Kwok Pui Choi, Taoyang Wu, Louxin Zhang, "Reconstruction of network evolutionary history from extant network topology and duplication history", arXiv (2012). Sections 2.1 and 2.3–2.5 (DMC model, duplication forest, backward operator, compatibility and likelihood), Section 2.6 (Lemma 1, Theorems 1 and 2), Section 2.7 (Problem 3) and the Appendix (proofs). <https://doi.org/10.48550/arXiv.1203.2430>. Published version: Bioinformatics Research and Applications (ISBRA 2012), Lecture Notes in Computer Science 7292 (2012), 165–176, <https://doi.org/10.1007/978-3-642-30191-9_16>; locators above refer to the arXiv version.
