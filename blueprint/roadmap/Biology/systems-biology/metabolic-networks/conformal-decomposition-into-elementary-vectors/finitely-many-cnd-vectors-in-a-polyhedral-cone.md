# Finitely many cND vectors in a polyhedral cone

This page asks whether a polyhedral cone has only finitely many conformally non-decomposable vectors, once vectors that differ by a positive factor are identified.

**Definitions.** For $x \in \mathbb{R}^r$ let $\operatorname{sign}(x) \in \{-,0,+\}^r$ be the sign function applied component-wise; write $\operatorname{sign}(x') \le \operatorname{sign}(x)$ when $x'_i \neq 0$ implies $\operatorname{sign}(x'_i) = \operatorname{sign}(x_i)$. In a convex cone $C$, a nonzero $x$ is *conformally non-decomposable* (cND) if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ and $\operatorname{sign}(x_1), \operatorname{sign}(x_2) \le \operatorname{sign}(x)$ forces $x_1 = \lambda x_2$ for some $\lambda > 0$. A polyhedral cone is $C = \{x \in \mathbb{R}^r : Ax \ge 0\}$ for a matrix $A \in \mathbb{R}^{m \times r}$.

**Proposition.** Let $C = \{x : Ax \ge 0\}$ be a polyhedral cone. Then $C$ has finitely many cND vectors up to positive scaling.

## Expansion

A general cone $\{Ax \ge 0\}$ is lifted to the s-cone $\{(x, Ax) : x \in C\}$, whose cND vectors correspond one to one with those of $C$.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.2, Proposition 9, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
