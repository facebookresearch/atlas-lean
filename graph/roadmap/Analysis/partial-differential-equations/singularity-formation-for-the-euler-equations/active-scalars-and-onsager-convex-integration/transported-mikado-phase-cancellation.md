# Phase cancellation in the transported Mikado stress

Write $\mathbb T^3=\mathbb R^3/\mathbb Z^3$ with its measure of total mass one. Let $K$ be a nonempty compact set of real symmetric positive-definite $3\times3$ matrices. Suppose $W(S,\xi)$ is a real vector field, smooth on a neighborhood of $K$ in the symmetric matrices times $\mathbb T^3$. For every $S\in K$, assume that the $\xi$-average of $W(S,\xi)\otimes W(S,\xi)$ is $S$ and that $\operatorname{div}_\xi(W(S,\xi)\otimes W(S,\xi))=0$, with the tensor divergence taken row by row. Let $C_k(S)$ be the Fourier coefficient of $W(S,\cdot)\otimes W(S,\cdot)$ at $k\in\mathbb Z^3$, using the basis $e^{2\pi\mathrm i k\cdot\xi}$.

At a fixed time, let $\Phi:\mathbb T^3\to\mathbb T^3$ be a smooth volume-preserving diffeomorphism, write $A(x)=D\Phi(x)$ in the flat coordinate frames, and set $A^{-T}=(A^{-1})^T$. Let $S:\mathbb T^3\to K$ and $\rho:\mathbb T^3\to[0,\infty)$ be smooth, with $\sqrt\rho$ smooth, and fix an integer $n\ge1$. For $w=\sqrt\rho\,A^{-1}W(S,n\Phi)$, $Q=\rho A^{-1}SA^{-T}$, and $B_k=\rho A^{-1}C_k(S)A^{-T}$, one has the identity

$$
\operatorname{div}(w\otimes w-Q)=\sum_{k\in\mathbb Z^3\setminus\{0\}}(\operatorname{div}B_k)e^{2\pi\mathrm i n k\cdot\Phi}.
$$

Matrix divergence is taken row by row. The arguments $n\Phi$ and the phases are well defined modulo the integer lattice.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, Onsager's conjecture for admissible weak solutions, Commun. Pure Appl. Math. 72(2) (2019), 229–274, doi:10.1002/cpa.21781; arXiv:1701.08678v1, §5.1, Eqs. (5.6)–(5.7), and §6.1.3, Eq. (6.10) and the divergence identity immediately following it.
