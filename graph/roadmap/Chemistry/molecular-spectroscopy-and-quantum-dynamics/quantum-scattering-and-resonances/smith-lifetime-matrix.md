# Smith Lifetime-Matrix Theorem

For any differentiable unitary multichannel S-matrix, Smith's lifetime matrix is Hermitian, its diagonal entries are flux-weighted averages of phase-derivative delays, and its trace is $2\hbar$ times the energy derivative of the eigenphase sum.

Let $I\subset\mathbb{R}$ be an open interval and $S:I\to U(N)$ a continuously differentiable map into the unitary $N\times N$ matrices, $N\ge1$. Define the lifetime matrix

$$
Q(E)=i\hbar\,S(E)\,\frac{dS(E)^{\dagger}}{dE}.
$$

1. $Q(E)$ is Hermitian for every $E\in I$, and $\tilde{Q}(E)=-i\hbar\,S(E)^{\dagger}\,dS(E)/dE=S(E)^{\dagger}Q(E)S(E)$ is Hermitian with the same eigenvalues (the proper delay times).

2. Writing $S_{ab}=|S_{ab}|e^{i\varphi_{ab}}$ with $\varphi_{ab}$ differentiable where $S_{ab}\neq0$,

    $$
    Q_{aa}=\hbar\sum_{b:\,S_{ab}\neq0}|S_{ab}|^2\,\frac{d\varphi_{ab}}{dE},
    $$

    a convex combination of the delays $\hbar\,d\varphi_{ab}/dE$ since $\sum_b|S_{ab}|^2=1$.

3. If $e^{2i\delta_1(E)},\dots,e^{2i\delta_N(E)}$ are the eigenvalues of $S(E)$ with eigenphases $\delta_j$ chosen so that $\sum_j\delta_j$ is continuously differentiable, then

    $$
    \operatorname{tr}Q(E)=-i\hbar\,\frac{d}{dE}\ln\det S(E)=2\hbar\,\frac{d}{dE}\sum_{j=1}^N\delta_j(E).
    $$

4. If $S(E)=S_0\,(1-iP\,\Gamma/(E-E_r+i\Gamma/2))$ with $S_0$ constant unitary, $E_r\in\mathbb{R}$, $\Gamma>0$, and $P$ an orthogonal projection of rank one, then $\operatorname{tr}Q(E)=\hbar\Gamma/((E-E_r)^2+\Gamma^2/4)$ and $\int_{-\infty}^{\infty}\operatorname{tr}Q(E)\,dE=2\pi\hbar$.

## Context

The lifetime matrix generalizes the Wigner time delay to many channels; its eigenvalues and trace quantify collision-complex lifetimes and resonance densities of states in unimolecular and chemical-reaction dynamics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating $SS^{\dagger}=1$ gives $S'S^{\dagger}=-S(S^{\dagger})'$, so $Q^{\dagger}=-i\hbar S'S^{\dagger}=Q$, and similarly for $\tilde{Q}$; unitary conjugation preserves eigenvalues. Part 2 expands $S_{ab}\overline{S_{ab}'}$ in modulus and phase and uses that $\frac{d}{dE}\sum_b|S_{ab}|^2=0$. Part 3 is Jacobi's formula $\frac{d}{dE}\ln\det S=\operatorname{tr}(S^{-1}S')$ with $S^{-1}=S^{\dagger}$ and $\det S=e^{2i\sum_j\delta_j}$. Part 4 uses that the resonant factor has eigenvalue $(E-E_r-i\Gamma/2)/(E-E_r+i\Gamma/2)$ on the range of $P$ and $1$ elsewhere, giving a Lorentzian trace whose integral is computed explicitly. Prerequisites are Jacobi's formula for matrix-valued functions and a differentiable choice of the logarithm of the determinant.

## Sources

- F. T. Smith, Lifetime Matrix in Collision Theory, Phys. Rev. 118, 349-356 (1960): [doi:10.1103/PhysRev.118.349](https://doi.org/10.1103/PhysRev.118.349)
