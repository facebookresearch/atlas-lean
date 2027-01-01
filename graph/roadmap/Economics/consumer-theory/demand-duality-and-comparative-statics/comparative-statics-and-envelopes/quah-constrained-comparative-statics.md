# Quah comparative statics of constrained optimization

Quah develops comparative statics for objectives on convex sets that move along budget-type constraints. A leading consequence is that a strictly concave, supermodular utility yields demand that is normal in every good.

**Setting.** Let $U:\mathbb{R}^l_+\to\mathbb{R}$ be continuous, strictly concave and supermodular for the componentwise order, and let $p\in\mathbb{R}^l_{++}$. For $w\ge 0$ let $x(p,w)$ be the unique maximizer of $U$ on $B(p,w)=\{x\in\mathbb{R}^l_+: p\cdot x\le w\}$.

**Theorem (Quah 2007).** For $0\le w'\le w''$,

$$
x(p,w')\le x(p,w'')\quad\text{componentwise},
$$

so every good is normal. More generally, objectives satisfying Quah's convex-set analogue of quasisupermodularity have maximizers that rise when constraint sets rise in the corresponding flexible set order; this general claim is only described here, and its precise definitions have to be added before it can be formalized.

## Expansion

- Define for $x,y$ in a convex set convex-combination analogues of join and meet that stay in the budget sets.
- Show that supermodularity and concavity give the required inequality on these operations.
- Show that budget sets increase in the flexible set order as wealth rises.
- Combine as in the lattice argument: optimality at $w'$ and $w''$ plus uniqueness forces $x(p,w')\le x(p,w'')$.

## Depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)
- [Budget set of nonnegative bundles](../../budget-sets/nonneg-budget-set.md)

## Proof depends on

- [Uniqueness of Marshallian demand under strict quasiconcavity](../../marshallian-demand/eq-of-is-marshallian-demand.md)
- [Existence of Marshallian demand for continuous utility](../../marshallian-demand/exists-is-marshallian-demand.md)

## Sources

- [Quah (2007), The Comparative Statics of Constrained Optimization Problems, Econometrica 75, 401–431](https://doi.org/10.1111/j.1468-0262.2006.00752.x)
