# Compactly supported functions lie in the tensor polynomial graph closure

Let $n\ge 1$ be an integer. For each $1\le j\le n$, let $A_j$ be self-adjoint on a complex separable Hilbert space $H_j$, let $d_j\ge 1$ be an integer, and let $\mu_j$ be a $\sigma$-finite Borel measure on $\mathbb R^{d_j}$. Suppose $U_j:H_j\to L^2(\mathbb R^{d_j},\mu_j)$ is unitary and conjugates $A_j$ to multiplication by $\lambda_j(x_j)=(x_j)_1$ on the full domain of functions $h\in L^2(\mathbb R^{d_j},\mu_j)$ with $\lambda_j h\in L^2(\mathbb R^{d_j},\mu_j)$. Let $P$ be a real polynomial in $n$ variables of total degree $N$, with $N=0$ for the zero polynomial. Let $T_P$ be the tensor polynomial on the common power domain $\mathcal D_N$, the finite linear span of pure tensors with $j$th factor in $D(A_j^N)$ for every $j$, where $A_j^0$ is the identity on $H_j$. Set $X=\prod_{j=1}^n\mathbb R^{d_j}$, $\mu=\mu_1\otimes\cdots\otimes\mu_n$, and $p(x_1,\ldots,x_n)=P(\lambda_1(x_1),\ldots,\lambda_n(x_n))$. Let $U$ be the unitary from the completed Hilbert tensor product of the $H_j$ to $L^2(X,\mu)$ satisfying $U(\psi_1\otimes\cdots\otimes\psi_n)(x_1,\ldots,x_n)=\prod_{j=1}^n(U_j\psi_j)(x_j)$ almost everywhere for all $\psi_j\in H_j$, and let $S=UT_PU^{-1}$ on $D(S)=U\mathcal D_N$. If $f\in L^2(X,\mu)$ vanishes almost everywhere outside a compact subset of $X$, there is a sequence $(g_m)_{m\ge 1}$ in $D(S)$ with $g_m\to f$ and $Sg_m\to pf$ in $L^2(X,\mu)$.

## Depends on

- [Tensor polynomial on the common power domain](tensor-polynomial-on-the-common-power-domain.md)

## Proof depends on

- [Product multiplication model for a real tensor polynomial](tensor-polynomial-multiplication-model.md)
- [Dense factor spans generate a dense completed tensor span](../../../../hilbert-spaces/hilbert-tensor-products/dense-span-completed-tmul.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf, §4.6, compact-support inclusion in the first paragraph of the proof of Theorem 4.17, p. 143.
