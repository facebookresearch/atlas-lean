# A static model with a minus-identity news matrix

**Proposition 3.** There is a purely static [otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md),
satisfying Assumptions 1–3, for which $M = -I_T$ for every $T \ge 1$. In particular, for no $T$ is $M$ a [P-matrix](linear-complementarity-problem.md) or an [S-matrix](linear-complementarity-problem.md).

The model, as in the source, is

$$a_t = \max\{0, b_t\},\qquad a_t = 1 - c_t,\qquad c_t = a_t - b_t,$$

with $x_t = (a_t, b_t, c_t)'$ and steady state $\mu = (1, 1, 0)'$.

*Proof.* Take $A = C = 0$ and

$$B = \begin{pmatrix}-1 & 1 & 0\\ 1 & 0 & 1\\ 1 & -1 & -1\end{pmatrix} .$$

- *Form.* Then $f_t = \mu_1 + (B_{1,\cdot} + I_{1,\cdot})(x_t - \mu) = b_t$, and the other two rows of $0 = B(x_t - \mu)$ read $a_t = 1 - c_t$ and $c_t = a_t - b_t$.
- *Assumptions.* $\det B = 1$, so the linear problem has the unique solution $x_t = \mu$, and Assumption 1 holds with $F = 0$. Assumption 2 holds since
    $A + B + C = B$, and Assumption 3 since $\mu_1 = 1$.

- *News responses.* In the problem with news, $a_t = b_t + y_t$ together with the other two equations gives $c_t = y_t$, $a_t = 1 - y_t$ and $b_t = 1 - 2y_t$, for
    every $t$ and every $x_0$. So $x^{(k)}_{1,t} - \mu_1 = -1$ if $t = k$ and $0$ otherwise, that is, $M = -I_T$.

- *Classes.* For $z = (1, 0, \dots, 0)'$, $z_i(Mz)_i \le 0$ for every $i$, so $M$ is not a P-matrix. For $y \ge 0$ with $y \ne 0$, $My = -y$ has a negative entry, so $M$
    is not an S-matrix. $\square$

The source proves this in its online Appendix H.5 by the same computation. Its remark relating this to Corollary 2 is not stated here.

## Depends on

- [Otherwise linear model with an occasionally binding constraint](otherwise-linear-model-with-an-occasionally-binding-constraint.md)
- [Linear complementarity problem](linear-complementarity-problem.md)

## Proof depends on

None.

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Proposition 3 (appendix p.10), and Appendix H.5, Proof of Proposition 3 (appendix pp.70–71).
