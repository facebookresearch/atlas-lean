# The canonical transformation between fully faithful outer adjoints

Let $t$ be an adjoint triple $F\dashv G\dashv R$, with
$F,R:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal C$, and suppose $F$ is full and
faithful (hence so is $R$). Write $\alpha:1_{\mathcal C}\to GF$ for the unit of
$F\dashv G$ and $\gamma:1_{\mathcal D}\to RG$ for the unit of $G\dashv R$.

The **left-to-right canonical transformation** $\phi=t.\mathrm{leftToRight}:F\to R$ has
component

$$
\phi_A=(R\alpha_A)^{-1}\circ\gamma_{FA}:FA\longrightarrow RGFA\longrightarrow RA.
$$

The inverse exists because $F$ is fully faithful. Equivalently, writing $\epsilon$ for the
counit of $F\dashv G$ and $\delta:GR\to1_{\mathcal C}$ for the invertible counit of
$G\dashv R$, its component is $\epsilon_{RA}\circ(F\delta_A)^{-1}$.
For the triple $p^*\dashv p_*\dashv p^!$ of a local geometric morphism, this is
$p^*\to p^!$. No limits, colimits, cartesian closure or topos hypothesis is required by the
construction.

## Sources

- Mathlib, [`CategoryTheory.Adjunction.Triple.leftToRight`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Triple.lean#L197 "CategoryTheory.Adjunction.Triple.leftToRight"),
  `Mathlib.CategoryTheory.Adjunction.Triple`, with its component formula and counit formula
  in `leftToRight_app` and `leftToRight_eq_counits`.
- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  Corollary 2.2(ii). [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
