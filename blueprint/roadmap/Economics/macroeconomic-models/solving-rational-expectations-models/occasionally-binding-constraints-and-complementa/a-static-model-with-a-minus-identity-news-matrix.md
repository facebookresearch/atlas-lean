# A static model with a minus-identity news matrix

**Proposition 3.** There is a purely static [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md),
satisfying Assumptions 1–3, for which $M = -I_T$ for every $T \ge 1$. In particular, for no $T$ is $M$ a [P-matrix](linear-complementarity-problem.md) or an [S-matrix](linear-complementarity-problem.md).

The model, as in the source, is

$$a_t = \max\{0, b_t\},\qquad a_t = 1 - c_t,\qquad c_t = a_t - b_t,$$

with $x_t = (a_t, b_t, c_t)'$ and steady state $\mu = (1, 1, 0)'$.

The source proves this in its online Appendix H.5. Its remark relating this to Corollary 2 is not stated here.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Proposition 3 (appendix p.10), and Appendix H.5, Proof of Proposition 3 (appendix pp.70–71).
