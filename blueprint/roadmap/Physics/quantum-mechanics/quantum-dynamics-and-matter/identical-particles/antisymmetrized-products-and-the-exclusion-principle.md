# Antisymmetrized products and the exclusion principle

The antisymmetrized product of $n$ one-particle states has squared norm equal to the Gram determinant of the states divided by $n!$; so it vanishes exactly when the states are linearly dependent, in particular when two of the particles are put in the same state.

**Theorem.** Let $\mathcal H$ be a complex inner product space and $n\ge1$. Give the algebraic tensor power $\mathcal H^{\otimes n}$ the inner product with $\langle x_1\otimes\cdots\otimes x_n,y_1\otimes\cdots\otimes y_n\rangle=\prod_i\langle x_i,y_i\rangle$. For a permutation $\sigma$ of $\{1,\dots,n\}$ let $P_\sigma$ be the linear map with $P_\sigma(x_1\otimes\cdots\otimes x_n)=x_{\sigma^{-1}(1)}\otimes\cdots\otimes x_{\sigma^{-1}(n)}$, and let

$$
\mathcal A=\frac1{n!}\sum_\sigma\operatorname{sgn}(\sigma)\,P_\sigma .
$$

Then $\mathcal A$ is an orthogonal projection, $\mathcal A^*=\mathcal A=\mathcal A^2$, and for all $\psi_1,\dots,\psi_n\in\mathcal H$

$$
\|\mathcal A(\psi_1\otimes\cdots\otimes\psi_n)\|^2=\frac1{n!}\det\big(\langle\psi_i,\psi_j\rangle\big)_{i,j=1}^n .
$$

Consequently $\mathcal A(\psi_1\otimes\cdots\otimes\psi_n)=0$ if and only if $\psi_1,\dots,\psi_n$ are linearly dependent; in particular it vanishes whenever $\psi_i=\psi_j$ for some $i\ne j$. If the $\psi_i$ are orthonormal, $\sqrt{n!}\,\mathcal A(\psi_1\otimes\cdots\otimes\psi_n)$ is a unit vector, the normalized Slater determinant.

Taking the states of $n$ identical fermions to be the range of $\mathcal A$, as Feynman's rule that the amplitude changes sign under exchange of two fermions requires, the theorem says that the antisymmetrized product of states with two equal entries is the zero vector, and more generally that an antisymmetrized product of dependent states is not a state at all. Since $\mathcal A$ is self-adjoint and $\mathcal A(\psi\otimes\psi\otimes x)=0$ for every $x\in\mathcal H^{\otimes(n-2)}$, every fermion state $\Psi=\mathcal A\Psi$ has amplitude $\langle\psi\otimes\psi\otimes x,\Psi\rangle=\langle\mathcal A(\psi\otimes\psi\otimes x),\Psi\rangle=0$: no state puts two fermions in the same one-particle state. For two particles $\mathcal A(\psi\otimes\varphi)=\tfrac12(\psi\otimes\varphi-\varphi\otimes\psi)$ and the squared norm is $\tfrac12(\|\psi\|^2\|\varphi\|^2-|\langle\psi,\varphi\rangle|^2)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Each $P_\sigma$ is unitary with $P_\sigma^*=P_{\sigma^{-1}}$ and $P_\sigma P_\tau=P_{\sigma\tau}$, which gives $\mathcal A^*=\mathcal A$ and $\mathcal A^2=\mathcal A$ by reindexing the double sum. Hence $\|\mathcal Ax\|^2=\langle x,\mathcal Ax\rangle$, and for $x=\psi_1\otimes\cdots\otimes\psi_n$

$$
\langle x,\mathcal Ax\rangle=\frac1{n!}\sum_\sigma\operatorname{sgn}(\sigma)\prod_i\langle\psi_i,\psi_{\sigma^{-1}(i)}\rangle=\frac1{n!}\det G ,
$$

with $G_{ij}=\langle\psi_i,\psi_j\rangle$, using $\operatorname{sgn}\sigma^{-1}=\operatorname{sgn}\sigma$. A Gram matrix has nonzero determinant exactly when the family is linearly independent, which in pinned Mathlib is `Matrix.det_gram_ne_zero_iff_linearIndependent`. That the product formula defines a positive definite inner product on the algebraic tensor power is standard and is the remaining prerequisite.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 4-1 and 4-7 ([official online edition](https://www.feynmanlectures.caltech.edu/III_04.html#Ch4-S7)); the source states that exchanging two identical fermions reverses the sign of the amplitude and deduces that two such particles cannot be in the same state.
