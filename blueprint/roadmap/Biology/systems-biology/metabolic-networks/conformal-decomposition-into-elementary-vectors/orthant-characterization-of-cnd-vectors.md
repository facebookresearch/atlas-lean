# Orthant characterization of cND vectors

This page relates the conformally non-decomposable vectors of a polyhedral cone to the extreme rays of the cone's intersections with closed orthants. It asks how the two notions match for a vector that lies in a given orthant.

**Definitions.** For $x \in \mathbb{R}^r$ let $\operatorname{sign}(x) \in \{-,0,+\}^r$ be the sign function applied component-wise; write $\operatorname{sign}(x') \le \operatorname{sign}(x)$ when $x'_i \neq 0$ implies $\operatorname{sign}(x'_i) = \operatorname{sign}(x_i)$. For $X \in \{-,0,+\}^r$, the corresponding **closed orthant** is $O = \{x : \operatorname{sign}(x) \le X\}$. In a convex cone $C$, a nonzero $x$ is

- *conformally non-decomposable* (cND) if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ and $\operatorname{sign}(x_1), \operatorname{sign}(x_2) \le \operatorname{sign}(x)$ forces $x_1 = \lambda x_2$ for some $\lambda > 0$;
- *extreme* if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ forces $x_1 = \lambda x_2$ for some $\lambda > 0$. For an extreme $x$, the set $\{\lambda x : \lambda > 0\}$ is an **extreme ray** of $C$, and $x$ spans it.

A polyhedral cone is $C = \{x \in \mathbb{R}^r : Ax \ge 0\}$ for a matrix $A \in \mathbb{R}^{m \times r}$. Its **elementary vectors** are its cND vectors.

**Proposition.** Let $C \subseteq \mathbb{R}^r$ be a polyhedral cone and $x \in C$ nonzero. For $x$ in a closed orthant $O$, $x$ is cND in $C$ if and only if $x$ spans an extreme ray of $C \cap O$.

## Expansion

An elementary vector need not be extreme: in the cone $\{3x_1 + x_2 \ge 0,\ -x_1 + x_2 \ge 0\}$ the positive $x_2$-axis is elementary but not an extreme ray.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.2, Proposition 10, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
