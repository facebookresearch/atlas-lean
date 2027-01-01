# Unimodularity theorem for demand types

Competitive equilibrium with indivisible goods exists for all agents of a given demand type and all feasible supplies exactly when the type's set of demand-change directions is unimodular.

**Setting.** There are $n\ge1$ kinds of indivisible goods and bundles are vectors in $\mathbb{Z}^n$. A valuation is a function $u:A\to\mathbb{R}$ on a finite nonempty domain $A\subseteq\mathbb{Z}^n$; at prices $p\in\mathbb{R}^n$ its demand set is $D_u(p)=\arg\max_{x\in A}(u(x)-p\cdot x)$. The valuation is concave if $A=\operatorname{conv}(A)\cap\mathbb{Z}^n$ and every $x\in A$ lies in $D_u(p)$ for some $p$. A vector of $\mathbb{Z}^n$ is primitive if its entries have greatest common divisor $1$.

**Definition (Demand type, unimodularity).** Let $\mathcal{D}\subseteq\mathbb{Z}^n$ be a finite set of primitive vectors spanning $\mathbb{R}^n$. A valuation is of demand type $\mathcal{D}$ if for every $p$ each edge of the polytope $\operatorname{conv}D_u(p)$ is parallel to a vector of $\mathcal{D}$. The set $\mathcal{D}$ is unimodular if every $n$ linearly independent vectors of $\mathcal{D}$ form a matrix of determinant $\pm1$.

**Theorem (Baldwin and Klemperer 2019).** The set $\mathcal{D}$ is unimodular if and only if, for every finite family of concave valuations $u^1,\dots,u^m$ of demand type $\mathcal{D}$ with domains $A^1,\dots,A^m$ and every supply $y\in\operatorname{conv}(A^1+\dots+A^m)\cap\mathbb{Z}^n$, there are prices $p$ and bundles $x^j\in D_{u^j}(p)$ with $x^1+\dots+x^m=y$.

The strong-substitutes type, spanned by the vectors $e^i$ and $e^i-e^k$, is unimodular, so this recovers existence under gross substitutes.

## Expansion

- Aggregate demand at any price is the Minkowski sum of individual demand sets, and for $y$ in the convex hull of the summed domains some price puts $y$ in the convex hull of aggregate demand, by polyhedral concave duality.
- If $\mathcal{D}$ is unimodular, every integer point of a Minkowski sum of lattice polytopes with edges in $\mathcal{D}$ splits into integer points of the summands.
- If $\mathcal{D}$ is not unimodular, choose a minimal linearly independent subfamily whose parallelepiped contains an integer point that is not a sum of some of its vectors. Splitting off one vector yields two concave valuations of type $\mathcal{D}$ whose aggregate demand hull contains an integer point that is not a sum of demanded bundles.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Baldwin and Klemperer, Understanding Preferences: Demand Types, and the Existence of Equilibrium With Indivisibilities, Econometrica 87 (2019), 867-932](https://doi.org/10.3982/ecta13693)
