# Demand type of a valuation

Fix $n$ indivisible goods. A *valuation* is a function $u : A \to \mathbb{R}$ on a finite nonempty set $A \subseteq \mathbb{Z}^n$ of bundles; coordinates may be negative (units sold), and utility is quasilinear. At a price vector $p \in \mathbb{R}^n$ (prices may be negative) the *demand set* is

$$D_u(p) = \operatorname{arg\,max}_{x \in A}\, \bigl(u(x) - p \cdot x\bigr),$$

which is nonempty because $A$ is finite and nonempty.

The *locus of indifference prices* of $u$ is $L_u = \{p \in \mathbb{R}^n : |D_u(p)| > 1\}$. Following the source's Definition 2.2, a *unique demand region* of $u$ is a set $\{p \in \mathbb{R}^n : D_u(p) = \{x\}\}$ for some $x \in A$, and a *facet* of $L_u$ is a set $F = \{p \in L_u : x_1, x_2 \in D_u(p)\}$ for some $x_1 \ne x_2$ in $A$ such that $F$ has dimension $n - 1$, the dimension of its affine hull.

For $x \ne y$ in $A$ let

$$P_{xy} = \{p : u(x) - p \cdot x = u(y) - p \cdot y \ge u(z) - p \cdot z \text{ for all } z \in A\},$$

the set of prices at which both $x$ and $y$ are demanded. Then $P_{xy} \subseteq L_u$, and every $p \in L_u$ lies in some $P_{xy}$, so $L_u = \bigcup_{x \ne y} P_{xy}$, a finite union of polyhedra, each cut out by one linear equation and finitely many linear inequalities. Since $x \ne y$, each $P_{xy}$ lies in the hyperplane $\{p : p \cdot (x - y) = u(x) - u(y)\}$, so it has dimension at most $n - 1$; the facets of $L_u$ are exactly the sets $P_{xy}$ of dimension $n - 1$. A set of dimension $n - 1$ lies in only one hyperplane, so if a facet equals both $P_{xy}$ and $P_{x'y'}$, then $x - y$ and $x' - y'$ are parallel; hence each facet $F = P_{x_1 x_2}$ has a primitive integer normal vector $v_F$, the primitive vector along $x_1 - x_2$, determined up to sign. Finally, $L_u$ is closed, as a finite union of closed sets, and at each price outside $L_u$ exactly one bundle is demanded: each unique demand region equals $\{p : u(x) - p \cdot x > u(z) - p \cdot z \text{ for all } z \ne x\}$ and so is open, and the unique demand regions cover the complement of $L_u$.

Let $\mathcal D \subsetneq \mathbb{Z}^n$ be a set of nonzero primitive integer vectors (vectors whose coordinates have greatest common divisor $1$) such that $-v \in \mathcal D$ whenever $v \in \mathcal D$. The *demand type defined by $\mathcal D$* consists of the valuations $u$ such that every facet $F$ of $L_u$ has a normal vector in $\mathcal D$; since $\mathcal D$ consists of primitive vectors and is closed under negation, this says $v_F \in \mathcal D$. A valuation belongs to every demand type that contains the normals of its facets.

Proposition 3.3 of the source gives a second description of demand types, by the changes in demand as prices move between unique demand regions; this page states no such result and uses only the definition by facet normals.

## Depends on

None.

## Proof depends on

None. The description of $L_u$, its facets, their normals and the unique demand regions is derived inline from the definitions.

## Sources

- E. Baldwin and P. Klemperer, "Understanding preferences: \"demand types\", and the existence of equilibrium with indivisibilities", *Econometrica* 87(3):867–932, 2019, <https://doi.org/10.3982/ECTA13693>: Section 2.1 (valuations), Section 2.2 (demand sets, Definition 2.1 of the locus of indifference prices, Definition 2.2 of unique demand regions and facets) and Section 3.1 (Definition 3.1 and Proposition 3.3).
