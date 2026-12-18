# Arthurs-Dalgarno Close-Coupling Theorem

For atom-rigid-rotor scattering, the total-angular-momentum basis block-diagonalizes the coupled radial equations by $J$, $M$ and parity, the blocks are independent of $M$, and degeneracy-averaged state-to-state cross sections follow from the fixed-$J$ S-matrices.

Let a structureless atom of reduced mass $\mu$ collide with a rigid linear rotor of moment of inertia $I$, with Hamiltonian

$$
H=-\frac{\hbar^2}{2\mu}\nabla_R^2+\frac{\mathbf{j}^2}{2I}+V(R,\cos\theta), \qquad \cos\theta=\hat{r}\cdot\hat{R},
$$

where $R=|\mathbf{R}|$ is the atom-rotor distance, $\hat{r}$ the rotor axis, and $V(R,\cos\theta)=\sum_{\lambda\ge0}v_\lambda(R)P_\lambda(\cos\theta)$ a real potential with $v_\lambda$ short range. For integers $j,l\ge0$ and $J$ with $|j-l|\le J\le j+l$, $|M|\le J$, define the coupled angular functions

$$
\mathcal{Y}^{JM}_{jl}(\hat{r},\hat{R})=\sum_{m_j,m_l}\langle j\,m_j\,l\,m_l|J\,M\rangle\,Y_{jm_j}(\hat{r})\,Y_{lm_l}(\hat{R}).
$$

1. The functions $\mathcal{Y}^{JM}_{jl}$ form an orthonormal basis of $L^2(S^2\times S^2)$; the matrix elements $\langle jlJM|P_\lambda(\hat{r}\cdot\hat{R})|j'l'J'M'\rangle$ vanish unless $J=J'$, $M=M'$ and $j+l+j'+l'$ is even, and they do not depend on $M$.

2. Expanding $\Psi=R^{-1}\sum_{j,l}u^{J}_{jl}(R)\,\mathcal{Y}^{JM}_{jl}$ gives, for each $J$ and parity $(-1)^{j+l}$, the coupled radial equations

    $$
    \left(\frac{d^2}{dR^2}-\frac{l(l+1)}{R^2}+k_j^2\right)u^J_{jl}(R)=\frac{2\mu}{\hbar^2}\sum_{j',l'}\langle jlJ|V|j'l'J\rangle\,u^J_{j'l'}(R),
    $$

    with $k_j^2=\frac{2\mu}{\hbar^2}\left(E-\frac{\hbar^2j(j+1)}{2I}\right)$, independent of $M$. For each $J$ and each $j$ at most $2\min(j,J)+1$ values of $l$ occur, so every block restricted to a finite set of rotor levels, in particular to the open ones, is finite.

3. If $S^J$ denotes the open-channel S-matrix of the $J$ block, the cross section from level $j$ to level $j'$, averaged over the $2j+1$ initial magnetic substates and summed over final ones, is

$$
\sigma(j\to j')=\frac{\pi}{(2j+1)k_j^2}\sum_{J}(2J+1)\sum_{l,l'}\left|\delta_{jj'}\delta_{ll'}-S^J_{j'l',jl}\right|^2 .
$$

## Context

Close coupling is the exact framework for rotationally inelastic molecular collisions, used to compute rate coefficients for interstellar and atmospheric line excitation and benchmarked against crossed-beam experiments.

## Depends on

None.

## Proof depends on

None.

## Expansion

Orthonormality and completeness of the coupled basis follow from those of spherical harmonics and unitarity of the Clebsch-Gordan transformation. By the spherical-harmonic addition theorem, $P_\lambda(\hat{r}\cdot\hat{R})$ is a rotational scalar formed from rank-$\lambda$ tensors in $\hat{r}$ and $\hat{R}$, so the Wigner-Eckart theorem gives conservation of $J$ and $M$ with $M$-independent reduced matrix elements, expressible through 3j and 6j symbols, and the parity of $Y_{\lambda}$ forces $j+l+j'+l'$ even. Projecting the Schroedinger equation onto the basis gives the radial equations. The cross section follows from the asymptotic plane-wave expansion in the coupled basis, summing over final $m_{j'}$ and averaging over initial $m_j$ with Clebsch-Gordan orthogonality. Prerequisites are angular-momentum recoupling algebra (3j and 6j symbols), the addition theorem, and multichannel radial scattering theory with an unbounded number of closed channels.

## Sources

- A. M. Arthurs, A. Dalgarno, The theory of scattering by a rigid rotator, Proc. R. Soc. Lond. A 256, 540-551 (1960): [doi:10.1098/rspa.1960.0125](https://doi.org/10.1098/rspa.1960.0125)
