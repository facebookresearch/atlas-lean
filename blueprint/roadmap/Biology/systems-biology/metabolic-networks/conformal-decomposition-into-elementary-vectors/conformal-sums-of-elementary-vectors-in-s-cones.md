# Conformal sums of elementary vectors in s-cones

This page asks whether every nonzero vector of an s-cone, such as the steady-state flux cone of a metabolic network, can be written as a sum of elementary vectors without cancellations, and how many terms such a sum needs.

**Definitions.** For $x \in \mathbb{R}^r$ let $\operatorname{supp}(x) = \{i : x_i \neq 0\}$ and $\operatorname{sign}(x) \in \{-,0,+\}^r$, the sign function applied component-wise; write $\operatorname{sign}(x') \le \operatorname{sign}(x)$ when $x'_i \neq 0$ implies $\operatorname{sign}(x'_i) = \operatorname{sign}(x_i)$. A sum $x = \sum_{e \in E} e$ is **conformal** if $\operatorname{sign}(e) \le \operatorname{sign}(x)$ for every $e \in E$ (no cancellations). In a convex cone $C$, a nonzero $x$ is *support-minimal* (SM) if every nonzero $x' \in C$ with $\operatorname{supp}(x') \subseteq \operatorname{supp}(x)$ has $\operatorname{supp}(x') = \operatorname{supp}(x)$.

For a linear subspace $S \subseteq \mathbb{R}^r$ and $0 \le d \le r$, the **s-cone** is $C(S,d) = \{(x, y) \in \mathbb{R}^{r-d} \times \mathbb{R}^d : (x,y) \in S,\ y \ge 0\}$. The steady-state flux cone $\{f : Nf = 0,\ f_i \ge 0 \text{ for irreversible } i\}$ of a metabolic network with stoichiometric matrix $N$ is an s-cone with $S = \ker N$, and its SM vectors are the elementary flux modes. The **elementary vectors** of an s-cone are its SM vectors. Here $\dim S$ is the dimension of the subspace $S$, and $|E|$ is the number of elements of a finite set $E$.

**Theorem.** Let $C(S,d)$ be an s-cone. Every nonzero $x \in C(S,d)$ is a conformal sum of elementary vectors: there is a finite set $E \subseteq C(S,d)$ of elementary vectors with $x = \sum_{e \in E} e$ and $\operatorname{sign}(e) \le \operatorname{sign}(x)$ for every $e \in E$. The set $E$ can be chosen linearly independent, and then $|E| \le \dim S$ and $|E| \le |\operatorname{supp}(x)|$.

## Expansion

For s-cones the proof is induction on $|\operatorname{supp}(x)|$ with one exchange step: if $x' \in C(S,d)$ is not proportional to $x$ and $\operatorname{supp}(x') \subseteq \operatorname{supp}(x)$, then moving along $x - \lambda x'$ to the first coordinate that vanishes gives a nonzero vector of the cone with $\operatorname{sign} \le \operatorname{sign}(x)$ and strictly smaller support; repeating peels off SM vectors without cancellation. This refines the Minkowski and Carathéodory theorems. In metabolic pathway analysis the theorem guarantees that every steady-state flux splits into elementary modes in which no reversible reaction runs backwards relative to the total flux.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.1, Theorem 3, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
