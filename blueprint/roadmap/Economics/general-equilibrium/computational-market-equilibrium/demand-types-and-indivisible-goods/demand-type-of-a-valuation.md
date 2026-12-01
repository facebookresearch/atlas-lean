# Demand type of a valuation

Fix $n$ indivisible goods. A *valuation* is a function $u : A \to \mathbb{R}$ on a finite set $A \subseteq \mathbb{Z}^n$ of bundles; coordinates may be negative (units sold), and utility is quasilinear. At a price vector $p \in \mathbb{R}^n$ (prices may be negative) the *demand set* is

$$D_u(p) = \operatorname{arg\,max}_{x \in A}\, \bigl(u(x) - p \cdot x\bigr).$$

The *locus of indifference prices* of $u$ is $L_u = \{p \in \mathbb{R}^n : |D_u(p)| > 1\}$. As Baldwin and Klemperer show (their Section 2.2, where $L_u$ is a tropical hypersurface), it is a finite union of $(n-1)$-dimensional polyhedral pieces, its *facets*, which separate the *unique demand regions*: the open regions of prices at which a single bundle is demanded.

Let $\mathcal D \subsetneq \mathbb{Z}^n$ be a set of nonzero primitive integer vectors (vectors whose coordinates have greatest common divisor $1$) such that $-v \in \mathcal D$ whenever $v \in \mathcal D$. The *demand type defined by $\mathcal D$* consists of the valuations $u$ such that every facet of $L_u$ has a normal vector in $\mathcal D$. A valuation belongs to every demand type that contains the normals of its facets.

Proposition 3.3 of the source gives a second description of demand types, by the changes in demand as prices move between unique demand regions; this page states no such result and uses only the definition by facet normals.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Baldwin and P. Klemperer, "Understanding preferences: \"demand types\", and the existence of equilibrium with indivisibilities", *Econometrica* 87(3):867–932, 2019, <https://doi.org/10.3982/ECTA13693>: Section 2.1 (valuations), Section 2.2 (demand sets, the locus of indifference prices, Definition 2.1, unique demand regions and facets) and Section 3.1 (Definition 3.1 and Proposition 3.3).
