# The conditional mean of the regressors is the optimal instrument

In the [IV model](sparse-optimal-instruments-and-lasso.md), suppose $E[\epsilon_i^2 \mid x_i] = \sigma^2$, $E\|d_i\|^2 < \infty$, and $E[D(x_i)D(x_i)']$ is nonsingular. Let $A$ be a Borel map with $E\|A(x_i)\|^2 < \infty$ and $Q_A = E[A(x_i)d_i']$ nonsingular, and put $\Omega_A = \sigma^2E[A(x_i)A(x_i)']$.

**Theorem.** In the order of positive semidefinite matrices,

$$
Q_A^{-1}\Omega_A(Q_A^{-1})' \succeq \sigma^2\bigl(E[D(x_i)D(x_i)']\bigr)^{-1},
$$

with equality for $A = D$. So the instrument $D(x_i) = E[d_i \mid x_i]$ minimizes the asymptotic variance $Q_A^{-1}\Omega_A(Q_A^{-1})'$ of the IV estimator.

**Proof.** Write $A = A(x_i)$ and $D = D(x_i)$. Since $E[(d_{il} - D_l)^2 \mid x_i] \ge 0$, taking expectations gives $E[D_l^2] \le E[d_{il}^2]$, so $D$ is square-integrable and every product below is integrable. Each entry of $A d_i'$ is integrable, and $A$ is measurable for the σ-field of $x_i$, so taking out what is known and integrating give $Q_A = E[A d_i'] = E\{A\, E[d_i' \mid x_i]\} = E[AD']$. Put $G = E[DD']$, which is positive definite, and $B = E[AD']G^{-1}$. Then

$$
0 \preceq E[(A - BD)(A - BD)'] = E[AA'] - E[AD']G^{-1}E[DA'],
$$

so $E[AA'] \succeq Q_AG^{-1}Q_A'$. Multiplying on the left by $Q_A^{-1}$ and on the right by $(Q_A^{-1})'$ preserves the order, which gives $Q_A^{-1}E[AA']\,(Q_A^{-1})' \succeq G^{-1}$. Multiplying by $\sigma^2$ gives the claim. For $A = D$, $Q_D = G$ and both sides equal $\sigma^2G^{-1}$.

The source states this classical fact in Section 2.1, citing Amemiya (1974), Chamberlain (1987) and Newey (1990); the proof above is written out here. The source also identifies $\sigma^2(E[DD'])^{-1}$ as the semiparametric efficiency bound, which this page does not state.

## Depends on

- [Sparse models for optimal instruments and Lasso estimation](sparse-optimal-instruments-and-lasso.md)

## Proof depends on

- [Taking out what is known](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md): $E[A d_i' \mid x_i] = A\, E[d_i' \mid x_i]$.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): $E\{E[V \mid x_i]\} = E[V]$.

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Section 2.1, the paragraph on the optimal instrument.
