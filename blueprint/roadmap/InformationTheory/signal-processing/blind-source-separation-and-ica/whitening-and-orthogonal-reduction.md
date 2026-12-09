# Whitening and orthogonal reduction of linear ICA

For any invertible instantaneous linear mixture $X = A S$ of uncorrelated unit-variance sources, the observation covariance $\Sigma_X = A A^{\mathsf{T}}$ is positive definite and every whitening map $Z = V X$ reduces the unknown mixing matrix to an orthogonal matrix $Q = V A \in O(d)$.

**Theorem.** Let $X = A S$ follow the instantaneous linear mixing model with $A \in \mathrm{GL}(d, \mathbb{R})$ and $\operatorname{Cov}(S) = I_d$. Then:

1. The observation covariance matrix $\Sigma_X = \mathbb{E}[X X^{\mathsf{T}}] = A A^{\mathsf{T}}$ is real symmetric positive definite ($x^{\mathsf{T}} \Sigma_X x = \|A^{\mathsf{T}} x\|_2^2 > 0$ for all nonzero $x \in \mathbb{R}^d$).
2. There exists an invertible whitening matrix $V \in \mathrm{GL}(d, \mathbb{R})$ (for example the unique symmetric positive-definite inverse square root $V = \Sigma_X^{-1/2} = U D^{-1/2} U^{\mathsf{T}}$ from an eigendecomposition $\Sigma_X = U D U^{\mathsf{T}}$ with $D = \operatorname{diag}(\mu_1, \dots, \mu_d)$, $\mu_j > 0$) satisfying $V \Sigma_X V^{\mathsf{T}} = I_d$.
3. For every whitening matrix $V$ with $V \Sigma_X V^{\mathsf{T}} = I_d$, the whitened random vector $Z = V X$ satisfies $\mathbb{E}[Z] = 0$, $\operatorname{Cov}(Z) = I_d$, and $Z = Q S$, where $Q = V A \in O(d)$ satisfies $Q Q^{\mathsf{T}} = Q^{\mathsf{T}} Q = I_d$. Moreover, any matrix $W \in \mathrm{GL}(d, \mathbb{R})$ giving $\operatorname{Cov}(W Z) = I_d$ is necessarily orthogonal ($W \in O(d)$), and recovering $Q$ recovers $A = V^{-1} Q$.

**Proof sketch.** Since $A$ is invertible, $A^{\mathsf{T}} x = 0$ implies $x = 0$, giving positive definiteness of $\Sigma_X = A A^{\mathsf{T}}$. Congruence of a positive-definite matrix to $I_d$ furnishes $V \in \mathrm{GL}(d, \mathbb{R})$ with $V \Sigma_X V^{\mathsf{T}} = I_d$. Then $Q Q^{\mathsf{T}} = V A A^{\mathsf{T}} V^{\mathsf{T}} = V \Sigma_X V^{\mathsf{T}} = I_d$, so $Q \in O(d)$ because $Q$ is square. Likewise $\operatorname{Cov}(W Z) = W W^{\mathsf{T}} = I_d$ forces $W \in O(d)$.

## Depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)

## Proof depends on

- [Instantaneous linear mixing model and ICA equivalence](instantaneous-linear-mixing-model.md)
- [Positive-definite matrices are congruent to the identity](../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/exists-is-unit-transpose-mul-mul-eq-one.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 2.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Sections 6.4 and 7.4, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
