# Longini–Ackerman–Elveback optimization of influenza vaccine distribution

Allocating a limited vaccine stock among age groups before an influenza epidemic so as to minimize total infections is a constrained optimization over the multigroup final-size equations, whose Kuhn–Tucker conditions favour the groups that contribute most to transmission.

Let $m\ge 2$ groups have sizes $N_i>0$ and next-generation contact matrix $(a_{ij})$ with nonnegative entries and irreducible, and let a fraction $v_i\in[0,1]$ of group $i$ be immunized before the epidemic, with total doses $\sum_iN_iv_i\le D$. The final attack fractions $z_i\in[0,1)$ among unvaccinated members solve the final-size system below.

**Theorem (Longini, Ackerman and Elveback, 1978).** Under the hypotheses above, the final attack fractions are the maximal solution of

$$
1-z_i=\exp\Bigl(-\sum_{j=1}^{m}a_{ij}(1-v_j)z_j\Bigr),\qquad i=1,\dots,m,
$$

total infections $\sum_iN_i(1-v_i)z_i(v)$ depend continuously on $v$, an optimal allocation exists, and every optimal allocation satisfies the Kuhn–Tucker conditions; it concentrates vaccine in the groups with the largest marginal reduction of total infections, which for influenza contact data are schoolchildren.

## Depends on

None.

## Proof depends on

- [Multitype final-size equation and convergence of its fixed-point iteration](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-symptomatic-size-of-epidemics/multitype-final-size-fixed-point-iteration.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/karush-kuhn-tucker-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multigroup final-size equations with pre-epidemic vaccination and their maximal solution.
2. Continuity and monotonicity of total infections in the allocation vector.
3. Existence of an optimum and the Kuhn-Tucker characterization of optimal allocations.

## Sources

- [I. M. Longini Jr., E. Ackerman and L. R. Elveback, *An optimization model for influenza A epidemics*, Mathematical Biosciences 38 (1978), 141-157](https://doi.org/10.1016/0025-5564(78)90023-8)
