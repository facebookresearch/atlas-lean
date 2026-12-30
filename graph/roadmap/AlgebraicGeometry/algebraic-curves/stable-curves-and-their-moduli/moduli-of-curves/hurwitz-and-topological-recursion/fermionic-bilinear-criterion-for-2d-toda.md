# Fermionic bilinear criterion for 2D Toda matrix elements

Let $A$ be a commutative $\mathbb Q$-algebra, let $\mathcal F$ be its charged semi-infinite wedge, and let $g$ be a charge-preserving $A$-linear automorphism of $\mathcal F$. On $\mathcal F\otimes_A\mathcal F$ set

$$
\Omega=\sum_{k\in\mathbb Z+\frac12}\psi_k\otimes\psi_k^*.
$$

On any pair of basis wedges a summand can be nonzero only where the position is unoccupied in the first wedge and occupied in the second. The two occupied sets differ at only finitely many positions. Assume $\Omega(g\otimes g)=(g\otimes g)\Omega$ and, for every $n\in\mathbb Z$, define $T_n(\mathbf t,\mathbf s)=\langle v_n,\Gamma_+(\mathbf t)g\Gamma_-(\mathbf s)v_n\rangle$.

Then $T_n$ is a $2$D Toda $\tau$-sequence: for every $n,m\in\mathbb Z$ and independent formal time sequences $\mathbf t,\mathbf t',\mathbf s,\mathbf s'$ indexed by the positive integers,

$$
\begin{aligned}
&\operatorname{Res}_z\,z^{n-m}e^{\xi(\mathbf t-\mathbf t',z)}
 T_n(\mathbf t-[z^{-1}],\mathbf s)\,T_m(\mathbf t'+[z^{-1}],\mathbf s')\\
&\qquad=\operatorname{Res}_z\,z^{n-m}e^{\xi(\mathbf s'-\mathbf s,z^{-1})}
 T_{n+1}(\mathbf t,\mathbf s+[z])\,T_{m-1}(\mathbf t',\mathbf s'-[z]).
\end{aligned}
$$

Here $z$ is formal, $[z]=(z^j/j)_{j\ge1}$, $\xi(\mathbf x,z)=\sum_{j\ge1}x_jz^j$, and $\operatorname{Res}_z$ takes the coefficient of $z^{-1}$ on both sides. The identity is coefficientwise in the times. At each fixed time monomial, the first exponential has bounded nonnegative powers of $z$, while the first pair of shifted functions has only nonpositive powers; on the right the roles of positive and negative powers are reversed. Thus the residue uses finite coefficient sums.

To obtain this convention from $\Omega$, put $\psi(z)=\sum_k\psi_k z^{k-1/2}$ and $\psi^*(z)=\sum_k\psi_k^*z^{-k-1/2}$, with both sums over $\mathbb Z+\tfrac12$. Their tensor residue is $\Omega$. On $v_n$, insertion generates single-row partitions at charge $n+1$, while removal generates single-column partitions at charge $n-1$ with alternating signs. By the Schur matrix coefficients these give $\psi(z)v_n=z^n\Gamma_-([z])v_{n+1}$ and $\psi^*(z)v_n=z^{-n}\Gamma_-(-[z])v_{n-1}$. Use the transposes of these identities on the left of the tensor matrix element and the original identities on the right. More explicitly, test the commutation relation on $\Gamma_-(\mathbf s)v_n\otimes\Gamma_-(\mathbf s')v_m$, against $\Gamma_- (\mathbf t)v_{n+1}\otimes\Gamma_-(\mathbf t')v_{m-1}$ under the product pairing. Commuting the currents past the fields gives the displayed exponentials, since $[\alpha_j,\psi(z)]=z^j\psi(z)$ and $[\alpha_j,\psi^*(z)]=-z^j\psi^*(z)$ for nonzero integers $j$, with brackets here denoting commutators.

## Depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)

## Proof depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)
- [Schur coefficients of the wedge vertex operators](schur-coefficients-of-wedge-vertex-operators.md)

## Sources

- A. Okounkov, [*Toda equations for Hurwitz numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0004/MRL-2000-0007-0004-a010.pdf), Math. Res. Lett. 7 (2000), §2.5, pp. 450–451 (time convention), and §2.6, p. 451 (the tensor commutation criterion and charged matrix elements (8)).
