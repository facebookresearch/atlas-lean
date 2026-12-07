# Unions of pseudo-RAFs and the maximum pseudo-RAF

This page concerns pseudo-RAFs of a catalytic reaction system. These are the sets of reactions whose reactants and some catalyst all lie in the food set or among the set's own products. It asks whether combining such sets keeps the property, and whether a largest such set exists.

**Setting.** A catalytic reaction system (CRS) is $Q = (X, \mathcal R, C, F)$: a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. For $r \in \mathcal R$ let $\rho(r)$ and $\pi(r)$ be its reactants and products, and for $\mathcal R' \subseteq \mathcal R$ let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$.

- $\mathcal R' \subseteq \mathcal R$ is a **pseudo-RAF (pRAF)** if every $r \in \mathcal R'$ has $\rho(r) \subseteq F \cup \pi(\mathcal R')$ and some catalyst $x$ with $(x, r) \in C$ and $x \in F \cup \pi(\mathcal R')$.
- A **maximum pRAF** of $Q$ is a pRAF of $Q$ that contains every pRAF of $Q$.

**Lemma.** A union of pRAFs is a pRAF; hence, if $Q$ has a pRAF, it has a unique maximum pRAF.

## Expansion

Reactants and products of a union are unions, and $F \cup \pi(\mathcal R_i) \subseteq F \cup \pi(\bigcup_j \mathcal R_j)$.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), Lemma 1, part (ii), and the remark following it, <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
