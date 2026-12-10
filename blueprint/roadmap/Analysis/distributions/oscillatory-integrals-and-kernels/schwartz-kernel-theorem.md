# Schwartz kernel theorem

Let $X \subseteq \mathbb{R}^{n_1}$ and $Y \subseteq \mathbb{R}^{n_2}$ be nonempty open sets ($n_1, n_2 \ge 1$). Every continuous linear map $A \colon C_c^\infty(Y) \to \mathcal{D}'(X)$ is represented by a unique distributional kernel $K \in \mathcal{D}'(X \times Y)$.

Here $C_c^\infty(Y)$ carries the Schwartz test-function topology and $\mathcal{D}'(X)$ carries the weak-* topology (equivalently, $A$ is sequentially continuous). For every $K \in \mathcal{D}'(X \times Y)$, the bilinear form

$$
(\varphi, \psi) \longmapsto \langle K, \varphi \otimes \psi \rangle, \qquad (\varphi \otimes \psi)(x, y) = \varphi(x)\psi(y),
$$

defines a continuous linear operator $A_K \colon C_c^\infty(Y) \to \mathcal{D}'(X)$ by setting $\langle A_K \psi, \varphi \rangle$ equal to $\langle K, \varphi \otimes \psi \rangle$ for all $\varphi \in C_c^\infty(X)$ and $\psi \in C_c^\infty(Y)$.

**Theorem.** The correspondence $K \mapsto A_K$ is a linear bijection between $\mathcal{D}'(X \times Y)$ and the space of continuous linear maps $C_c^\infty(Y) \to \mathcal{D}'(X)$. Moreover, $K$ lies in $C^\infty(X \times Y)$ if and only if $A_K$ extends to a linear operator $\mathcal{E}'(Y) \to C^\infty(X)$ that is sequentially continuous for weak convergence in $\mathcal{E}'(Y)$. An operator $A_K$ is *properly supported* if both coordinate projections $\pi_X, \pi_Y$ restricted to $\operatorname{supp}(K) \subseteq X \times Y$ are proper maps; every properly supported operator maps $C_c^\infty(Y)$ into $\mathcal{E}'(X)$.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Compactly supported distributions and finite order](compactly-supported-distributions.md)

## Proof depends on

- [Compactly supported distributions and finite order](compactly-supported-distributions.md)
- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 5.2.1 and Theorem 5.2.6, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 18.1 (properly supported operators), [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
