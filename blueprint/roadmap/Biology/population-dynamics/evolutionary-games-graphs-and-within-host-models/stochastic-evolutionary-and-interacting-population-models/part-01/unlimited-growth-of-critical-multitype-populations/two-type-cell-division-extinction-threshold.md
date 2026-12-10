# Two-type cell division extinction threshold

This page concerns Klebaner's two-type cell division model. This model is a state-dependent two-type Galton–Watson process with Bernoulli offspring indicators and density-dependent corrections to its mean matrix. The page asks for the critical total correction strength that separates extinction from survival.

**Two-type cell division model.** This is a state-dependent multitype Galton–Watson process with $d = 2$ types, as in [Extinction criterion for critical state-dependent multitype Galton–Watson processes](extinction-criterion-for-critical-state-dependen.md). Given the state $z = (z_1, z_2)$, a type-$i$ cell has $X_{i,j}(z) \in \{0, 1\}$ offspring of type $j$ (Bernoulli offspring indicators), with $P(X_{i,1}(z) = 0, X_{i,2}(z) = 0) > 0$. Let $b_i(z) = P(X_{i,1}(z) = 1, X_{i,2}(z) = 1)$ be the probability that a type-$i$ cell has offspring of both types, and assume $b_i(z) \to b_i$ as $\|z\| \to \infty$. The mean matrix is

$$
M(z) = \begin{pmatrix} p & 1-p \\ p' & 1-p' \end{pmatrix} + \begin{pmatrix} \dfrac{c_1 a_{1,1}(z_1)}{z_1 a_{1,1}(z_1) + z_2 a_{2,1}(z_2)} & \dfrac{c_2 a_{1,2}(z_1)}{z_1 a_{1,2}(z_1) + z_2 a_{2,2}(z_2)} \\ \dfrac{c_1 a_{2,1}(z_2)}{z_1 a_{1,1}(z_1) + z_2 a_{2,1}(z_2)} & \dfrac{c_2 a_{2,2}(z_2)}{z_1 a_{1,2}(z_1) + z_2 a_{2,2}(z_2)} \end{pmatrix}.
$$

So the base mean matrix has rows $(p, 1-p)$ and $(p', 1-p')$ with $p, p' \in (0,1)$. The density-dependent corrections have total strengths $c_1, c_2 > 0$, and the $a_{i,j}$ are arbitrary functions that do not vanish for $x > 0$.

**Theorem.** In this model,
$$
c_1 + c_2 < \frac{p'}{1-p+p'}\, b_1 + \frac{1-p}{1-p+p'}\, b_2 \;\Rightarrow\; \text{almost sure extinction},
$$
and the reverse strict inequality gives survival with positive probability.

This sharpens Klebaner's bounds ($c_1 + c_2 < \min(b_1,b_2)$ for extinction, $c_1 + c_2 > \max(b_1,b_2)$ for survival).

## Depends on

- [Extinction criterion for critical state-dependent multitype Galton–Watson processes](extinction-criterion-for-critical-state-dependen.md)

## Proof depends on

- [Extinction criterion for critical state-dependent multitype Galton–Watson processes](extinction-criterion-for-critical-state-dependen.md)

## Sources

- E. Adam, *Criterion of unlimited growth for critical multidimensional stochastic models*, arXiv:1502.04046 (2015). <https://doi.org/10.48550/arXiv.1502.04046>. Published version: Advances in Applied Probability 48(4) (2016), 972–988, <https://doi.org/10.1017/apr.2016.61>. The result is Corollary 3.1 (Example in Section 3.2) of the arXiv version.
