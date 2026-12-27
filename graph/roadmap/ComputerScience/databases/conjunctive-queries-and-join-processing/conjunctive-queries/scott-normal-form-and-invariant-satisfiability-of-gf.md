# Scott normal form and guarded-bisimulation-invariant satisfiability for the guarded fragment

Let $\tau$ be a finite relational signature and let $\phi \in \mathrm{GF}[\tau]$ be a sentence of the [guarded fragment](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md).

1. There exist a finite set $\sigma$ of fresh relation symbols with $|\sigma| \le |\phi|$ and a sentence $\psi \in \mathrm{GF}[\tau \cup \sigma]$ with $\mathrm{width}(\psi) = \mathrm{width}(\phi)$ in *Scott normal form*,

    $$
    \psi = \bigwedge_j (\forall \bar x.\,\alpha_j)\,\vartheta_j(\bar x) \;\wedge\; \bigwedge_i (\forall \bar x.\,\beta_i)\,(\exists \bar y.\,\gamma_i)\,\psi_i(\bar x, \bar y),
    $$

    where $\alpha_j, \beta_i, \gamma_i$ are atomic guards and $\vartheta_j, \psi_i$ are quantifier-free, such that $\psi \models \phi$ and every $\tau$-structure $\mathfrak A \models \phi$ admits a $(\tau \cup \sigma)$-expansion $\mathfrak B \models \psi$.
2. A nonempty [guarded bisimulation invariant](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md) $I$ over $\tau \cup \sigma$ is said to *satisfy* $\psi$ when:
    - every vertex of $I$ is labeled by a guarded atomic $(\tau \cup \sigma)$-type that satisfies all universal conjuncts $(\forall \bar x.\,\alpha_j)\,\vartheta_j(\bar x)$ of $\psi$; and
    - for every vertex $v$ labeled by a type $t(\bar u)$, every existential conjunct $(\forall \bar x.\,\beta_i)\,(\exists \bar y.\,\gamma_i)\,\psi_i(\bar x, \bar y)$ of $\psi$, and every tuple $\bar x$ of variables from $\bar u$ (possibly with repetitions) such that $t(\bar u) \models \beta_i(\bar x)$, there exist a vertex $w$ labeled by a guarded atomic type $s(\bar v)$ and tuples $\bar x', \bar y$ of variables from $\bar v$ such that $s(\bar v) \models \gamma_i(\bar x', \bar y) \wedge \psi_i(\bar x', \bar y)$, and when $\bar x$ is nonempty, an edge from $v$ to $w$ labeled by a partial bijection $\rho$ matching the distinct variables occurring in $\bar x$ to the corresponding variables of $\bar x'$ (with $s|_{\bar x'} = t|_{\bar x}$).

    Then $\phi$ is satisfiable if and only if there exists a nonempty guarded bisimulation invariant $I$ satisfying $\psi$ whose vertices are labeled by distinct guarded atomic types (in particular, $I$ is finite).

## Depends on

- [Guarded fragment of first-order logic](../../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/guarded-and-fluted-fragments/guarded-fragment.md)
- [Guarded bisimulation invariants and weakly N-acyclic covers](guarded-bisimulation-invariants-and-weakly-n-acyclic-covers.md)

## Sources

- V. Bárány, G. Gottlob and M. Otto, "Querying the Guarded Fragment", *Logical Methods in Computer Science* 10(2:3), 2014, pp. 1–35, doi:10.2168/LMCS-10(2:3)2014 (read in the published version at arXiv:1309.5822v4, <https://arxiv.org/abs/1309.5822v4>), Section 2.1, Lemma 2.1 (p. 9) and Proposition 2.2 (p. 10); the printed witness bullet on p. 9 omits the explicit guard conjunct $\gamma_i(\bar x', \bar y)$, which is part of $(\exists \bar y.\,\gamma_i)\,\psi_i := \exists \bar y\,(\gamma_i \wedge \psi_i)$ (p. 8) and is required for the equivalence.
- E. Grädel, "On the restraining power of guards", *Journal of Symbolic Logic* 64(4), 1999, pp. 1719–1742, Lemmas 3.1 and 3.4 (not read; unverified) (original source credited by Bárány, Gottlob and Otto).
