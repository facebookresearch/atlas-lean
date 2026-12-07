# RAFs are exactly the F-generated pseudo-RAFs

This page compares two closure conditions on a set of reactions in a catalytic reaction system. The RAF condition uses the molecules generated from the food set, and the weaker pseudo-RAF condition uses the food set together with all products. It asks how the two notions relate.

**Setting.** A catalytic reaction system (CRS) is $Q = (X, \mathcal R, C, F)$: a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. For $r \in \mathcal R$ let $\rho(r)$ and $\pi(r)$ be its reactants and products, and for $\mathcal R' \subseteq \mathcal R$ let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$. The **closure** $\mathrm{cl}_{\mathcal R'}(F)$ is the smallest set containing $F$ that contains $\pi(r)$ whenever it contains $\rho(r)$, for $r \in \mathcal R'$.

- A nonempty $\mathcal R' \subseteq \mathcal R$ is an **RAF** if every $r \in \mathcal R'$ has $\rho(r) \subseteq \mathrm{cl}_{\mathcal R'}(F)$ and some catalyst $x$ with $(x, r) \in C$ and $x \in \mathrm{cl}_{\mathcal R'}(F)$.
- $\mathcal R'$ is a **pseudo-RAF (pRAF)** if every $r \in \mathcal R'$ has $\rho(r) \subseteq F \cup \pi(\mathcal R')$ and some catalyst in $F \cup \pi(\mathcal R')$.
- $\mathcal R'$ is **$F$-generated** if $\mathrm{cl}_{\mathcal R'}(F) = F \cup \pi(\mathcal R')$.

**Lemma.** The RAFs of $Q$ are exactly its nonempty $F$-generated pRAFs.

## Expansion

An RAF satisfies the pRAF conditions because $\mathrm{cl}_{\mathcal R'}(F) \subseteq F \cup \pi(\mathcal R')$, and it is $F$-generated; conversely, for an $F$-generated pRAF the two reference sets coincide.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), Lemma 1, part (i), <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
