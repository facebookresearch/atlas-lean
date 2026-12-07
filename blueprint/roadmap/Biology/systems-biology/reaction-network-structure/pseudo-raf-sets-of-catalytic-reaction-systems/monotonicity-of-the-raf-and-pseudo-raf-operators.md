# Monotonicity of the RAF and pseudo-RAF operators

This page concerns the two pruning maps behind RAF detection in a catalytic reaction system. One map keeps the reactions supported by the closure of the food set. The other keeps the reactions supported by the food set and all products. It asks how these maps behave when the reaction set grows.

**Setting.** A catalytic reaction system (CRS) is $Q = (X, \mathcal R, C, F)$: a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. For $r \in \mathcal R$ let $\rho(r)$ and $\pi(r)$ be its reactants and products, and for $\mathcal R' \subseteq \mathcal R$ let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$. The **closure** $\mathrm{cl}_{\mathcal R'}(F)$ is the smallest set containing $F$ that contains $\pi(r)$ whenever it contains $\rho(r)$, for $r \in \mathcal R'$.

Let $2^{\mathcal R}$ be the set of all subsets of $\mathcal R$, and define $f, p : 2^{\mathcal R} \to 2^{\mathcal R}$ by

$$f(\mathcal R') = \{ r \in \mathcal R' : \exists (x,r) \in C,\ \rho(r) \cup \{x\} \subseteq \mathrm{cl}_{\mathcal R'}(F)\},\qquad p(\mathcal R') = \{ r \in \mathcal R' : \exists (x,r) \in C,\ \rho(r) \cup \{x\} \subseteq F \cup \pi(\mathcal R')\}.$$

Below, $\mathcal R_1$ and $\mathcal R_2$ are subsets of $\mathcal R$.

**Lemma.** $f$ and $p$ are monotone: $\mathcal R_1 \subseteq \mathcal R_2$ implies $f(\mathcal R_1) \subseteq f(\mathcal R_2)$ and $p(\mathcal R_1) \subseteq p(\mathcal R_2)$.

## Expansion

Closures and product sets grow with $\mathcal R'$.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), Lemma 2 (Monotonicity), <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
