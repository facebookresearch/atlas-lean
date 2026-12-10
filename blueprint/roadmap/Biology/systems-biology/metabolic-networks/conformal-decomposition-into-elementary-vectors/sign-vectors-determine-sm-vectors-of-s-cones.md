# Sign vectors determine SM vectors of s-cones

This page asks how far the sign vector of a support-minimal vector of an s-cone fixes that vector, and whether an s-cone has only finitely many elementary vectors once vectors that differ by a positive factor are identified.

**Definitions.** For $x \in \mathbb{R}^r$ let $\operatorname{supp}(x) = \{i : x_i \neq 0\}$ and $\operatorname{sign}(x) \in \{-,0,+\}^r$, the sign function applied component-wise. In a convex cone $C$, a nonzero $x$ is *support-minimal* (SM) if every nonzero $x' \in C$ with $\operatorname{supp}(x') \subseteq \operatorname{supp}(x)$ has $\operatorname{supp}(x') = \operatorname{supp}(x)$. For a linear subspace $S \subseteq \mathbb{R}^r$ and $0 \le d \le r$, the **s-cone** is $C(S,d) = \{(x, y) \in \mathbb{R}^{r-d} \times \mathbb{R}^d : (x,y) \in S,\ y \ge 0\}$. The **elementary vectors** of an s-cone are its SM vectors. Two vectors $x, x'$ are positive multiples of each other when $x = \lambda x'$ for some $\lambda > 0$.

**Proposition.** In an s-cone $C(S,d)$, two SM vectors with the same sign vector are positive multiples of each other; hence there are finitely many elementary vectors up to positive scaling.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.1, Proposition 4, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
