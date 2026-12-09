# Characterization of partition-dependent expected utility on a filtration

*Setting.* Let $S$ be a state space and $\Pi^*$ the set of finite partitions of $S$ (descriptions), with $\sigma(\pi)$ the algebra of unions of cells of $\pi$, and $\pi' \ge \pi$ when $\sigma(\pi') \supseteq \sigma(\pi)$; $\pi \vee \pi'$ is the coarsest common refinement. Let $\Pi = \{\pi_t\}_{t=0}^T$ ($T$ finite or $T = \infty$) be a *filtration*: $\pi_0 = \{S\}$ and $\pi_{t+1} > \pi_t$ (strictly finer). Let $\mathcal C = \bigcup_t \pi_t$ (the described events) and $\mathcal E = \bigcup_t \sigma(\pi_t)$. Let $X$ be a finite set of prizes and $\Delta X$ its set of lotteries; an *act* is a map $f : S \to \Delta X$, and $\mathcal F_\pi$ is the set of acts with $f^{-1}(p) \in \sigma(\pi)$ for every $p$; $\mathcal F = \bigcup_t \mathcal F_{\pi_t}$. The primitive is a family $\{\succsim_\pi\}_{\pi \in \Pi}$ of relations, $\succsim_\pi$ on $\mathcal F_\pi$. For acts $f, g \in \mathcal F$, $\pi(f, g)$ is the first $\pi_t$ with $f, g \in \mathcal F_{\pi_t}$, and $f \succsim g$ means $f \succsim_{\pi(f,g)} g$. For $E \in \sigma(\pi)$, $E$ is *$\pi$-null* if

$$(p \text{ on } E, f \text{ on } E^c) \sim_\pi (q \text{ on } E, f \text{ on } E^c)$$

for all $f \in \mathcal F_\pi$ and lotteries $p, q$.

A *support function* is a $\nu : \mathcal C \to [0, \infty)$ with $\sum_{E \in \pi} \nu(E) > 0$ for every $\pi \in \Pi$. A *partition-dependent expected utility (PDEU) representation* is a pair $(u, \nu)$ of a nonconstant affine $u : \Delta X \to \mathbb R$ and a support function $\nu$ such that for all $\pi \in \Pi$ and $f, g \in \mathcal F_\pi$, $f \succsim_\pi g$ iff $\int_S u \circ f\, d\mu_\pi \ge \int_S u \circ g\, d\mu_\pi$, where $\mu_\pi$ is the probability on $\sigma(\pi)$ with $\mu_\pi(E) = \nu(E) / \sum_{F \in \pi} \nu(F)$ for $E \in \pi$.

The axioms, for all $\pi \in \Pi$:

1. Weak order: $\succsim_\pi$ is complete and transitive.
2. Independence: for $f, g, h \in \mathcal F_\pi$ and $\alpha \in (0, 1)$, $f \succ_\pi g$ implies $\alpha f + (1-\alpha) h \succ_\pi \alpha g + (1-\alpha) h$.
3. Archimedean continuity: if $f \succ_\pi g \succ_\pi h$, there are $\alpha, \beta \in (0, 1)$ with $\alpha f + (1-\alpha) h \succ_\pi g \succ_\pi \beta f + (1-\beta) h$.
4. Nondegeneracy: $f \succ_\pi g$ for some $f, g \in \mathcal F_\pi$.
5. State independence: for $\pi$-nonnull $E \in \sigma(\pi)$, lotteries $p, q$ and $f \in \mathcal F_\pi$, $p \succsim_{\{S\}} q$ iff

    $$(p \text{ on } E, f \text{ on } E^c) \succsim_\pi (q \text{ on } E, f \text{ on } E^c).$$

6. Sure-thing principle: for $E \in \mathcal E$ and acts $f, g, h, h'$ in $\mathcal F$,

    $$(f \text{ on } E, h \text{ on } E^c) \succsim (g \text{ on } E, h \text{ on } E^c)$$

    iff

    $$(f \text{ on } E, h' \text{ on } E^c) \succsim (g \text{ on } E, h' \text{ on } E^c).$$

**Theorem.** For a filtration $\{\pi_t\}_{t=0}^T$, the family $\{\succsim_{\pi_t}\}$ admits a PDEU representation if and only if it satisfies Axioms 1–6.

## Depends on

None beyond the definitions on this page.

## Sources

- D. S. Ahn and H. Ergin, "Framing contingencies", *Econometrica* 78(2) (2010), 655–695, <https://doi.org/10.3982/ECTA7019>, Section 2 (partitions, refinement, $\mathcal C$, $\mathcal E$, prizes, lotteries, acts, $\mathcal F_\pi$, Definition 1 null events), Section 3 (Definitions 2–3), Section 4.1 (Axioms 1–6, Definition 5) and Section 4.2 (filtrations and Theorem 1). The source fixes a general family $\Pi$ containing $\{S\}$ and closed under meets and joins; the page states the filtration case of Theorem 1.
