# Equivalence of SM, swND and cND in s-cones

This page compares three ways to single out the minimal vectors of an s-cone: support-minimality, support-wise non-decomposability and conformal non-decomposability. It asks how these three conditions relate in that setting.

**Definitions.** For $x \in \mathbb{R}^r$ let $\operatorname{supp}(x) = \{i : x_i \neq 0\}$ and $\operatorname{sign}(x) \in \{-,0,+\}^r$, the sign function applied component-wise; write $\operatorname{sign}(x') \le \operatorname{sign}(x)$ when $x'_i \neq 0$ implies $\operatorname{sign}(x'_i) = \operatorname{sign}(x_i)$. In a convex cone $C$, a nonzero $x$ is

- *support-minimal* (SM) if every nonzero $x' \in C$ with $\operatorname{supp}(x') \subseteq \operatorname{supp}(x)$ has $\operatorname{supp}(x') = \operatorname{supp}(x)$;
- *support-wise non-decomposable* (swND) if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ and $\operatorname{supp}(x_1), \operatorname{supp}(x_2) \subseteq \operatorname{supp}(x)$ forces $\operatorname{supp}(x_1) = \operatorname{supp}(x_2)$;
- *conformally non-decomposable* (cND) if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ and $\operatorname{sign}(x_1), \operatorname{sign}(x_2) \le \operatorname{sign}(x)$ forces $x_1 = \lambda x_2$ for some $\lambda > 0$.

For a linear subspace $S \subseteq \mathbb{R}^r$ and $0 \le d \le r$, the **s-cone** is $C(S,d) = \{(x, y) \in \mathbb{R}^{r-d} \times \mathbb{R}^d : (x,y) \in S,\ y \ge 0\}$.

**Proposition.** In an s-cone, support-minimality, support-wise non-decomposability and conformal non-decomposability coincide.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.1, Proposition 5, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
