# Conformal decomposition in polyhedral cones

This page asks whether every nonzero vector of a general polyhedral cone can be written as a sum of elementary vectors without cancellations, and how many terms such a sum needs.

**Definitions.** For $x \in \mathbb{R}^n$ let $\operatorname{supp}(x) = \{i : x_i \neq 0\}$ and $\operatorname{sign}(x) \in \{-,0,+\}^n$, the sign function applied component-wise; write $\operatorname{sign}(x') \le \operatorname{sign}(x)$ when $x'_i \neq 0$ implies $\operatorname{sign}(x'_i) = \operatorname{sign}(x_i)$. A sum $x = \sum_{e \in E} e$ is **conformal** if $\operatorname{sign}(e) \le \operatorname{sign}(x)$ for every $e \in E$ (no cancellations). In a convex cone $C$, a nonzero $x$ is *conformally non-decomposable* (cND) if $x = x_1 + x_2$ with nonzero $x_1, x_2 \in C$ and $\operatorname{sign}(x_1), \operatorname{sign}(x_2) \le \operatorname{sign}(x)$ forces $x_1 = \lambda x_2$ for some $\lambda > 0$.

A polyhedral cone is $C = \{x \in \mathbb{R}^r : Ax \ge 0\}$ for a matrix $A \in \mathbb{R}^{m \times r}$, so that $Ax \in \mathbb{R}^m$ for $x \in C$. The **elementary vectors** of $C$ are its cND vectors. Here $\dim C$ is the dimension of the linear span of $C$, and $|E|$ is the number of elements of a finite set $E$.

**Theorem.** Let $C = \{x : Ax \ge 0\}$ be a polyhedral cone. Every nonzero $x \in C = \{x : Ax \ge 0\}$ is a conformal sum of cND vectors of $C$: there is a finite set $E \subseteq C$ of cND vectors with $x = \sum_{e \in E} e$ and $\operatorname{sign}(e) \le \operatorname{sign}(x)$ for every $e \in E$. The set $E$ can be chosen such that $|E| \le \dim C$ and $|E| \le |\operatorname{supp}(x)| + |\operatorname{supp}(Ax)|$.

## Expansion

A general cone $\{Ax \ge 0\}$ is lifted to the s-cone $\{(x, Ax) : x \in C\}$, whose cND vectors correspond one to one with those of $C$. This refines the Minkowski and Carathéodory theorems.

## Sources

- S. Müller, G. Regensburger, "Elementary vectors and conformal sums in polyhedral geometry and their relevance for metabolic pathway analysis", Frontiers in Genetics 7 (2016) 90, Section 3.2, Theorem 8, <https://doi.org/10.3389/fgene.2016.00090>, PMCID: PMC4877377.
