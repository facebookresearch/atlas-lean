# Two-state TKF91 insertion–deletion process on a tree

**Sequences and events.** Fix rates $\eta, \lambda, \mu > 0$ and a probability law $\pi = (\pi_0, \pi_1)$ on the digits $\{0, 1\}$. A state is a finite binary word $\sigma$, the empty word included, preceded by an implicit *immortal link*; its *gaps* are numbered $0, \dots, |\sigma|$, gap $0$ lying just after the immortal link and gap $i + 1$ just after site $i$. Every site carries an *identity*. The sites of a starting word are identified by their positions; a new site gets a fresh identity, which on a tree records the edge where it was born. Independently, the following local events occur:

- *resampling:* each site is set to digit $b$ at rate $\eta\pi_b$, for each $b \in \{0, 1\}$. When $b$ is the site's current digit, the word does not change. Resampling keeps the site's identity;
- *deletion:* each site is deleted at rate $\mu$. The identity removed is that of the first site of the maximal run of equal digits that ends at the deleted site;
- *insertion:* at each gap, a new site with digit $b$ is born at rate $\lambda\pi_b$, for each $b \in \{0, 1\}$. Its fresh identity is placed at the beginning of the maximal run of $b$'s ending just before that gap.

The observed word changes in the same way whichever site of a run is deleted or receives the new identity. These are the conventions of Legried and Roch's Section 2.2 for sites within runs of equal digits.

The process is the jump–hold chain of these events. It waits an exponential time whose rate is the total rate of all events, same-digit resampling included, and then performs one event chosen with probability proportional to its rate. Let $P_t(\sigma, \cdot)$ be the law at time $t$ of the observed word started from $\sigma$. For words $\sigma \ne \tau$, the generator $Q(\sigma, \tau)$ is the total rate of the events that turn $\sigma$ into $\tau$, and $Q(\sigma, \sigma) = -\sum_{\tau \ne \sigma} Q(\sigma, \tau)$ is minus the total rate of the events that change the word. For $\lambda < \mu$, let $\Pi$ be the law of a word whose length $M$ has $\mathbb P(M = m) = (1 - \lambda/\mu)(\lambda/\mu)^m$ for $m \ge 0$ and whose digits, given the length, are independent with law $\pi$.

**Trees.** A tree is a finite rooted binary tree with an elapsed time on each edge, measured in the time units of the rates. It is *ultrametric* when every edge time is nonnegative (zero allowed) and all root-to-leaf times are equal. A *point* of the tree is the root, or a time $t \in [0, t_e]$ from the parent end of an edge $e$ of time $t_e$. A point $a$ is an *ancestor* of a point $p$ when $a$ lies on the path from the root to $p$, $p$ itself included.

The root word is drawn from $\Pi$, with its sites identified by their positions. The chain then runs along each edge for the edge's time from the decorated sequence at its parent end, driven by randomness that is independent across edges and independent of the root word. Two sites, at points $p$ and $q$, are *homologous* when some common ancestor point of $p$ and $q$ carries a site whose identity is that of both. An *alignment* of $n$ sequences places the sites of each sequence, in order, into common columns, each column holding at least one site. It is *true* when two sites of different sequences share a column exactly when they have the same identity.

**Theorem.**

1. For every edge and every starting decorated sequence, almost surely the jump times of the chain tend to infinity: it makes finitely many jumps in finite time.
2. For $t \ge 0$, $P_t(\sigma, \cdot)$ is a probability law on words, and $P_{a+b}(\sigma, \cdot) = \sum_\rho P_a(\sigma, \rho) P_b(\rho, \cdot)$ for all $a, b \ge 0$.
3. For all words $\sigma, \tau$, the right derivative of $t \mapsto P_t(\sigma, \{\tau\})$ at $t = 0$ is $Q(\sigma, \tau)$.
4. For every word $\sigma$, the off-diagonal rates $Q(\sigma, \tau)$, $\tau \ne \sigma$, are summable, and

    $$\sum_{\tau \ne \sigma} Q(\sigma, \tau) = \lambda(|\sigma| + 1) + \mu|\sigma| + \eta\pi_1|\sigma|_0 + \eta\pi_0|\sigma|_1,$$

    where $|\sigma|_b$ counts the digits of $\sigma$ equal to $b$.
5. If $\lambda < \mu$, then:
   - $\Pi$ is a probability law, and it is invariant: $\sum_\sigma \Pi(\sigma) P_t(\sigma, \cdot) = \Pi$ for every $t \ge 0$;
   - under $\Pi$ the length satisfies $\mathbb P(|\sigma| = m) = (1 - \lambda/\mu)(\lambda/\mu)^m$, and given $|\sigma| = m$ the digits are independent with law $\pi$, for every $m \ge 0$;
   - under $\Pi$, $\mathbb P(|\sigma| > L) = (\lambda/\mu)^{L+1}$ for every $L \ge 0$.
6. If $\lambda < \mu$, then for every ultrametric tree:
   - the joint law of the root word and the driving randomness is a probability law;
   - the edges' driving randomness is mutually independent and independent of the root word;
   - at every point the decorated sequence is measurable, and its word has law $\Pi$;
   - almost surely, at every point the sites have distinct identities;
   - almost surely, two sites at any two points are homologous exactly when they have the same identity;
   - almost surely, for every $n \ge 1$ and points $p_1, \dots, p_n$, an alignment of the decorated sequences at $p_1, \dots, p_n$ is true exactly when two sites of different sequences share a column exactly when they are homologous.

## Remarks

The source's claims beyond the statement above. Legried and Roch's Definition 1 runs the process on "$\mathcal{S} := \text{“}\bullet\text{”} \otimes \bigcup_{M\geq 1} \{0,1\}^M$", and their equation (1) gives the stationary length law "$\gamma_{M} = \left(1 - \frac{\lambda}{\mu}\right)\left(\frac{\lambda}{\mu}\right)^{M}, \qquad M \in \mathbb{Z}_+$" (both Section 2.1).

## Expansion

Ignoring substitutions, the length performs a linear birth–death chain with birth rate $\lambda(M+1)$ (the immortal link keeps the empty sequence from being absorbing) and death rate $\mu M$. Detailed balance $\mathbb P(M=m+1)\,\mu(m+1)=\mathbb P(M=m)\,\lambda(m+1)$ gives the geometric law, which is normalizable exactly when $\lambda<\mu$. The exit rate counts $|\sigma|+1$ possible insertion points, $|\sigma|$ deletions, and only the substitutions that change a digit ($0\to1$ at rate $\eta\pi_1$, $1\to0$ at rate $\eta\pi_0$). The geometric length tail is what lets alignment analyses truncate sequence lengths at $O(\log(1/\delta))$ with failure probability $\delta^2$.

## Sources

- Brandon Legried and Sebastien Roch, "Pairwise sequence alignment at arbitrarily large evolutionary distance", The Annals of Applied Probability 34 (2024), 2714–2732, <https://doi.org/10.1214/23-aap2009>; numbering as in arXiv:2207.12543: Section 2.1: Definition 1, the stationary length distribution in equation (1), and the exit-rate formula, equation (2), derived in Lemma 6 of the appendix; Section 2.2: site identities within runs of equal digits, homology and true alignment.
- J. L. Thorne, H. Kishino, J. Felsenstein, "An evolutionary model for maximum likelihood alignment of DNA sequences", Journal of Molecular Evolution 33 (1991) 114–124, <https://doi.org/10.1007/BF02193625>.
