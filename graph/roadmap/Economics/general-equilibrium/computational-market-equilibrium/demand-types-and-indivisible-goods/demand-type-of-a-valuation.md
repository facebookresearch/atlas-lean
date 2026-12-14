# Demand type of a valuation

Fix a nonnegative integer $n$, the number of indivisible goods. A *valuation* is a function $u : A \to \mathbb{R}$ on a finite set $A \subseteq \mathbb{Z}^n$ of bundles, possibly empty; coordinates may be negative (units sold), and utility is quasilinear. At a price vector $p \in \mathbb{R}^n$ (prices may be negative) the *demand set* is

$$D_u(p) = \operatorname{arg\,max}_{x \in A}\, \bigl(u(x) - p \cdot x\bigr).$$

For $A=\varnothing$ the demand set is empty at each price. The *locus of indifference prices* of $u$ is $L_u = \{p \in \mathbb{R}^n : |D_u(p)| > 1\}$. A *facet* of $L_u$ is a set $F = \{p \in L_u : x_1, x_2 \in D_u(p)\}$, for some $x_1 \ne x_2$ in $A$, that is nonempty and has dimension $n - 1$: the differences $p - q$ of its points span a vector space of dimension $n - 1$, the direction of its affine hull. Here $n-1$ is an integer, so there are no facets for $n=0$. An integer vector $v \in \mathbb{Z}^n$ is *normal* to $F$ if $(p - q) \cdot v = 0$ for all $p, q \in F$.

Let $\mathcal D \subseteq \mathbb{Z}^n$ be a set of integer vectors. The valuation $u$ is of the *demand type defined by $\mathcal D$* if every facet of $L_u$ has a normal vector in $\mathcal D$. The zero vector is allowed; when there are no facets the condition is vacuous.

## Sources

- E. Baldwin and P. Klemperer, "Understanding preferences: \"demand types\", and the existence of equilibrium with indivisibilities", *Econometrica* 87(3):867–932, 2019, <https://doi.org/10.3982/ECTA13693>: Section 2.1 (valuations), Section 2.2 (demand sets, Definition 2.1 of the locus of indifference prices, Definition 2.2 and footnote 7 for facets) and Section 3.1 (Definition 3.1). Definition 3.1 defines demand types for sets $\mathcal D$ of nonzero primitive integer vectors closed under negation; the definition above allows any set of integer vectors.
