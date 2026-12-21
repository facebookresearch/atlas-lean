# Exponential decay bound for a Hurwitz matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) have [eigenvalues](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha_1, \dots, \alpha_m$ satisfying $\operatorname{Re} \alpha_j < 0$ for every $j$, and let $\|\cdot\|$ be the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $\mathbb C^{n \times n}$. Then for every $\alpha < \min_{1 \le j \le m} (-\operatorname{Re} \alpha_j)$, there exists a constant $C = C(\alpha) > 0$ such that the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md) satisfies

$$\|\exp(t A)\| \le C e^{-\alpha t} \qquad \text{for every } t \ge 0.$$

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)

## Expansion

- Prove that for an invertible matrix $U$ putting $A = U J U^{-1}$ in [Jordan canonical form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md), $\|\exp(t A)\| \le \|U\|\, \|\exp(t J)\|\, \|U^{-1}\|$ for every $t \ge 0$ (Teschl, 2012, Section 3.2, proof of Corollary 3.6, p. 71).
- Prove that for every $\alpha \in \mathbb R$ and $t \ge 0$, $\|\exp(t A)\| = e^{-\alpha t} \|\exp(t(A + \alpha I))\|$ (Teschl, 2012, Section 3.2, proof of Corollary 3.6, p. 71).
- Prove that when $\operatorname{Re}(\alpha_j + \alpha) < 0$ for every eigenvalue $\alpha_j$ of $A$, every entry of $\exp(t(J + \alpha I))$ is bounded on $[0, \infty)$ (stated without proof in Teschl, 2012, Section 3.2, proof of Corollary 3.6, Equation (3.44), p. 71).

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary online version of the American Mathematical Society edition (Graduate Studies in Mathematics 140, 2012), <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf> (PDF of 4 December 2013, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e): §3.2, Corollary 3.6 and its proof, Equation (3.44), p. 71.
