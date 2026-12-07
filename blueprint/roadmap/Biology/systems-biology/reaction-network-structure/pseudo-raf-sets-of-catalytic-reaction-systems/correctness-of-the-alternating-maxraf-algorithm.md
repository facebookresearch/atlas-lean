# Correctness of the alternating maxRAF algorithm

This page concerns an algorithm that looks for the maximum RAF of a catalytic reaction system. It alternates the cheap pseudo-RAF pruning map with the closure-based RAF pruning map, so that it calls the expensive closure computation less often. It asks what the algorithm returns.

**Setting.** A catalytic reaction system (CRS) is $Q = (X, \mathcal R, C, F)$: a finite set $X$ of molecule types, a finite set $\mathcal R$ of reactions, a catalysis relation $C \subseteq X \times \mathcal R$ and a food set $F \subseteq X$. For $r \in \mathcal R$ let $\rho(r)$ and $\pi(r)$ be its reactants and products, and for $\mathcal R' \subseteq \mathcal R$ let $\pi(\mathcal R') = \bigcup_{r \in \mathcal R'} \pi(r)$. The **closure** $\mathrm{cl}_{\mathcal R'}(F)$ is the smallest set containing $F$ that contains $\pi(r)$ whenever it contains $\rho(r)$, for $r \in \mathcal R'$.

- A nonempty $\mathcal R' \subseteq \mathcal R$ is an **RAF** if every $r \in \mathcal R'$ has $\rho(r) \subseteq \mathrm{cl}_{\mathcal R'}(F)$ and some catalyst $x$ with $(x, r) \in C$ and $x \in \mathrm{cl}_{\mathcal R'}(F)$.
- If $Q$ contains an RAF, the union of all RAFs of $Q$ is an RAF that contains every RAF of $Q$. This is the **maximum RAF (maxRAF)** of $Q$.

Let $2^{\mathcal R}$ be the set of all subsets of $\mathcal R$, and define $f, p : 2^{\mathcal R} \to 2^{\mathcal R}$ by

$$f(\mathcal R') = \{ r \in \mathcal R' : \exists (x,r) \in C,\ \rho(r) \cup \{x\} \subseteq \mathrm{cl}_{\mathcal R'}(F)\},\qquad p(\mathcal R') = \{ r \in \mathcal R' : \exists (x,r) \in C,\ \rho(r) \cup \{x\} \subseteq F \cup \pi(\mathcal R')\}.$$

Write $p^0(\mathcal R') = \mathcal R'$ and $p^{n}(\mathcal R') = p(p^{n-1}(\mathcal R'))$ for $n \ge 1$. Let $\mathrm{fix}_p(\mathcal R')$ be the result of iterating $p$ from $\mathcal R'$ until a fixed point (possibly $\emptyset$), that is, $p^n(\mathcal R')$ for the smallest $n > 0$ with $p^n(\mathcal R') = p^{n-1}(\mathcal R')$ or $p^n(\mathcal R') = \emptyset$.

**Theorem.** Set $\mathcal R_0 = \mathcal R$ and, for $k \ge 0$, $\mathcal R_{k+1} = f(\mathrm{fix}_p(\mathcal R_k))$, stopping at the first $k$ with $f(\mathcal R_k) = \mathcal R_k$ or $\mathcal R_k = \emptyset$. The output is the maximum RAF (maxRAF) of $Q$ if $Q$ contains an RAF, and $\emptyset$ otherwise.

## Expansion

The maxRAF $\mathcal R_m$ is a fixed point of both $f$ and $p$, so by monotonicity $\mathcal R_m = p^n(\mathcal R_m) \subseteq p^n(\mathcal R_k)$ and $\mathcal R_m = f(\mathcal R_m) \subseteq f(\cdot)$ at every stage; thus $\mathcal R_m \subseteq \mathcal R_k$ for all $k$. The sequence decreases, so it stops; a nonempty set with $f(\mathcal R_k) = \mathcal R_k$ is an RAF containing $\mathcal R_m$, hence equals it. If there is no RAF, $f$ has no nonempty fixed point and the sequence ends at $\emptyset$.

## Sources

- W. Hordijk, J. I. Smith, M. Steel, "Algorithms for detecting and analysing autocatalytic sets", Algorithms for Molecular Biology (2015), Theorem 1, <https://doi.org/10.1186/s13015-015-0042-8>, PMCID PMC4428007.
