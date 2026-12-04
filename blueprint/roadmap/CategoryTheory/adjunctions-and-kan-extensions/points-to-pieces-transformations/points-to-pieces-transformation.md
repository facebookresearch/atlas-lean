# The canonical transformation of an adjoint triple with fully faithful middle functor

Let $t$ be an adjoint triple $F\dashv G\dashv H$, with $F,H:\mathcal C\to\mathcal D$ and
$G:\mathcal D\to\mathcal C$, and suppose $G$ is full and faithful. Write $\alpha$ for the unit
of $F\dashv G$ and $\epsilon$ for the counit of $G\dashv H$.

The **canonical transformation** $\theta=t.\mathrm{rightToLeft}:H\to F$ is the unique natural
transformation whose whiskering by $G$ is

$$
G\theta_X=\alpha_X\circ\epsilon_X:\;GHX\longrightarrow X\longrightarrow GFX .
$$

It exists and is unique because whiskering by the full and faithful $G$ is full and faithful on
natural transformations. Equivalently, $\theta_X=F\epsilon_X\circ\beta_{HX}^{-1}$, where
$\beta$ is the invertible counit of $F\dashv G$. For a cohesive adjoint string
$p_!\dashv p^*\dashv p_*$, this is the points-to-pieces map $p_*\to p_!$.
No limit, colimit, cartesian-closure or topos hypothesis is involved.

## Sources

- Mathlib, [`CategoryTheory.Adjunction.Triple.rightToLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Triple.lean#L112 "CategoryTheory.Adjunction.Triple.rightToLeft"),
  `Mathlib.CategoryTheory.Adjunction.Triple`, at the pinned revision.
- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Lemma 2.1 and Corollary 2.2(i).
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
