# Uniqueness of equilibrium under a P-matrix Jacobian

Let $f_1, \dots, f_m$ be smooth demand functions as in [smooth regular exchange economy](../../structure-of-equilibrium-and-comparative-statics/regular-economies-and-global-analysis/smooth-regular-exchange-economy.md), with $\ell \ge 2$ commodities, and let $\omega$ be an endowment profile. If the matrix $-J_\omega(\hat{p}, 1)$ has all of its principal minors positive for every $\hat{p} \in \mathbb{R}^{\ell - 1}_{++}$, then $\omega$ has at most one equilibrium price.

## Remarks

This is the economic application of the Gale–Nikaido global univalence theorem: a $P$-matrix condition on the Jacobian of excess demand, in numeraire coordinates, rules out multiple equilibria.

## Proof sketch

Write $\hat{Z}(\hat{p})$ for the first $\ell - 1$ coordinates of $Z_\omega(\hat{p}, 1)$; its Jacobian is $J_\omega(\hat{p}, 1)$. The map $-\hat{Z}$ is differentiable on the open set $\mathbb{R}^{\ell - 1}_{++}$ with a $P$-matrix Jacobian, so by the Gale–Nikaido theorem it is injective on each closed cube $[1/k, k]^{\ell - 1}$, and hence on their union $\mathbb{R}^{\ell - 1}_{++}$. By Walras's law, equilibrium prices in $S$ correspond bijectively to zeros of $\hat{Z}$ through $p \mapsto (p^1 / p^\ell, \dots, p^{\ell - 1} / p^\ell)$, so there is at most one.

## Depends on

- [Smooth regular exchange economy](../../structure-of-equilibrium-and-comparative-statics/regular-economies-and-global-analysis/smooth-regular-exchange-economy.md)

## Proof depends on

- [Gale–Nikaido global univalence theorem for P-matrices](../../../../Analysis/calculus-in-normed-spaces/gale-nikaido-global-univalence-theorem.md)

## Sources

- David Gale and Hukukane Nikaido, "The Jacobian matrix and global univalence of mappings", *Mathematische Annalen* 159(2):81–93, 1965, [doi:10.1007/bf01360282](https://doi.org/10.1007/bf01360282).
