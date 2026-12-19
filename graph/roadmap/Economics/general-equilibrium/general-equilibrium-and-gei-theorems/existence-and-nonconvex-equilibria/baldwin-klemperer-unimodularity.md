# Baldwin-Klemperer unimodularity theorem

Baldwin and Klemperer characterized when indivisibilities cannot destroy equilibrium: competitive equilibrium exists for all concave valuations of a demand type and all feasible supplies exactly when the demand type is unimodular.

**Setting.** There are $n$ indivisible goods; a valuation is $u:A\to\mathbb{R}$ on a finite set $A\subseteq\mathbb{Z}^{n}$ with quasilinear money, and demand is $D_u(p)=\arg\max_{x\in A}\{u(x)-p\cdot x\}$. The valuation is concave if every $x\in A$ lies in $D_u(p)$ for some $p$ and $D_u(p)=\operatorname{conv}D_u(p)\cap\mathbb{Z}^{n}$ for every $p$. A set $\mathcal{D}$ of primitive integer vectors, closed under negation, is the demand type of $u$ when every edge of every $\operatorname{conv}D_u(p)$ is parallel to an element of $\mathcal{D}$. The set $\mathcal{D}$ is unimodular if every linearly independent subset of $\mathcal{D}$ is a basis of the lattice $\mathbb{Z}^{n}\cap\operatorname{span}_{\mathbb{R}}$ of that subset; when $\mathcal{D}$ spans $\mathbb{R}^{n}$, this means every $n$ linearly independent elements have determinant $\pm 1$.

**Theorem (Baldwin and Klemperer 2019).** For a finite set $\mathcal{D}$ as above, the following are equivalent:

- $\mathcal{D}$ is unimodular;
- for every finite family $u^1,\dots,u^m$ of concave valuations of demand type $\mathcal{D}$, with domains $A^1,\dots,A^m$, and every supply $x\in A^1+\dots+A^m$, there is a price $p\in\mathbb{R}^{n}$ with

$$
x\in D_{u^1}(p)+\dots+D_{u^m}(p).
$$

## Depends on

[Demand type of a valuation](../../computational-market-equilibrium/demand-types-and-indivisible-goods/demand-type-of-a-valuation.md)

## Proof depends on

None.

## Expansion

- Encode each valuation by its tropical hypersurface, the locus of prices with non-unique demand; demand type is the set of facet normals.
- Show that aggregate demand of concave valuations is governed by the union of the hypersurfaces and that equilibrium can fail only at an intersection whose cell is not a lattice-point-convex polytope.
- Prove that every intersection cell is lattice-point convex precisely when the facet normals form a unimodular set, and build explicit two-agent counterexamples otherwise.

## Sources

- [Baldwin and Klemperer (2019), Understanding Preferences: Demand Types, and the Existence of Equilibrium With Indivisibilities, Econometrica 87, 867-932](https://doi.org/10.3982/ecta13693)
