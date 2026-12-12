# Rouse Normal-Mode Relaxation Spectrum

The overdamped Langevin dynamics of a Gaussian bead-spring chain of $N$ beads decouples into independent Ornstein-Uhlenbeck normal modes with relaxation times $\tau_p=\zeta/\big(4k\sin^2(p\pi/(2N))\big)\sim\zeta N^2b^2/(3\pi^2k_BTp^2)$, and the center of mass diffuses with $D=k_BT/(N\zeta)$.

Let $N\ge 2$, $b>0$, $\zeta>0$, $T>0$, and set $k=3k_BT/b^2$. Bead positions $R_1(t),\dots,R_N(t)\in\mathbb{R}^3$ evolve by

$$
\zeta\,dR_i=-\nabla_{R_i}U\,dt+\sqrt{2\zeta k_BT}\,dW_i,\qquad U=\frac{k}{2}\sum_{i=1}^{N-1}|R_{i+1}-R_i|^2,
$$

where $W_1,\dots,W_N$ are independent standard Brownian motions in $\mathbb{R}^3$. For $p=0,1,\dots,N-1$ let $\phi_p(i)=\cos\big(p\pi(i-\tfrac12)/N\big)$ and define the normal coordinates $X_p=\frac{1}{N}\sum_{i=1}^N\phi_p(i)R_i$. Then:

1. $-\nabla_{R_i}U=-k\sum_j L_{ij}R_j$, where $L$ is the Laplacian of the path graph on $N$ vertices, and $L\phi_p=\lambda_p\phi_p$ with $\lambda_p=4\sin^2\big(p\pi/(2N)\big)$; the vectors $\phi_p$ are mutually orthogonal.

2. The processes $X_0,\dots,X_{N-1}$ are independent. For $p\ge 1$, $X_p$ is a three-dimensional Ornstein-Uhlenbeck process

    $$
    dX_p=-\frac{X_p}{\tau_p}\,dt+\sqrt{\frac{k_BT}{N\zeta}}\,dB_p,\qquad \tau_p=\frac{\zeta}{4k\sin^2\big(p\pi/(2N)\big)},
    $$

    with $B_p$ standard Brownian motions; in its stationary state $\langle X_p(t)\cdot X_p(0)\rangle=\langle|X_p|^2\rangle e^{-|t|/\tau_p}$ with $\langle|X_p|^2\rangle=b^2/\big(8N\sin^2(p\pi/(2N))\big)$.

3. For each fixed $p\ge 1$, $\displaystyle\lim_{N\to\infty}\frac{\tau_p}{N^2}=\frac{\zeta b^2}{3\pi^2k_BT\,p^2}$.

4. The center of mass $X_0=\frac1N\sum_iR_i$ satisfies $X_0(t)-X_0(0)=\sqrt{2D}\,B_0(t)$ with $D=k_BT/(N\zeta)$, so $\langle|X_0(t)-X_0(0)|^2\rangle=6Dt$.

## Context

The Rouse model is the reference theory of unentangled polymer dynamics, explaining the $N^2$ scaling of the longest relaxation time and the $N^{-1}$ scaling of diffusion in melts of short chains. Its spectrum is the spectrum of the discrete Neumann Laplacian on a path.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is the gradient computation together with the explicit diagonalization of the path Laplacian by discrete cosine vectors, using trigonometric sum identities for orthogonality and $\sum_i\phi_p(i)^2=N/2$ for $p\ge 1$. Projecting the stochastic differential equation onto $\phi_p$ gives a linear SDE for each $X_p$ with drift $-k\lambda_pX_p/\zeta$ and noise $\frac1N\sum_i\phi_p(i)\sqrt{2k_BT/\zeta}\,dW_i$, whose components are independent across $p$ by orthogonality; the Ornstein-Uhlenbeck stationary variance gives item 2. Item 3 uses $\sin x\sim x$, and item 4 uses $\sum_iL_{ij}=0$ so that spring forces cancel in the center of mass. Prerequisites: diagonalization of the path Laplacian, linear SDE solutions and Gaussian independence from orthogonal projections.

## Sources

- P. E. Rouse, A theory of the linear viscoelastic properties of dilute solutions of coiling polymers, J. Chem. Phys. 21 (1953) 1272-1280, [doi:10.1063/1.1699180](https://doi.org/10.1063/1.1699180)
