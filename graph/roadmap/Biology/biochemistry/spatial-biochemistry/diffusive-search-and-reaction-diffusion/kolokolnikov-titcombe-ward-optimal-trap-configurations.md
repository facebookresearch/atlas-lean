# Kolokolnikov-Titcombe-Ward theorem: asymptotics and optimization of the principal Neumann eigenvalue with small traps

For diffusion in a simply connected planar domain with reflecting walls and N small identical absorbing traps, the principal eigenvalue has an expansion in the inverse logarithm of the trap size whose second term is a discrete energy of the trap positions.

Let $\Omega\subset\mathbb R^2$ be a bounded simply connected domain with smooth boundary, $x_1,\dots,x_N$ distinct points of $\Omega$, and $\Omega_\varepsilon=\Omega\setminus\bigcup_j(x_j+\varepsilon\mathcal D)$ for a fixed compact shape $\mathcal D$ with logarithmic capacity $d>0$, the same for all traps. Let $\lambda(\varepsilon)$ be the principal eigenvalue of $-\Delta$ on $\Omega_\varepsilon$ with Neumann conditions on $\partial\Omega$ and Dirichlet conditions on the traps, and $\nu=-1/\log(\varepsilon d)$. Let $G(x;y)$ satisfy $-\Delta G=\delta_y-1/|\Omega|$, $\partial_nG=0$ on $\partial\Omega$, $\int_\Omega G\,dx=0$, $G(x;y)=-\frac1{2\pi}\log|x-y|+R(x;y)$, and let $\mathcal G$ have entries $G(x_i;x_j)$ for $i\ne j$ and $R(x_j;x_j)$ on the diagonal, $p=\sum_{i,j}\mathcal G_{ij}$.

**Theorem (Kolokolnikov, Titcombe and Ward, 2005).** Under the hypotheses above, as $\varepsilon\to0$, the two-term expansion of the source's principal result for $N$ identical traps holds:

$$
\lambda(\varepsilon)=\frac{2\pi N\nu}{|\Omega|}-\frac{4\pi^{2}\nu^{2}}{|\Omega|}\,p(x_1,\dots,x_N)+O(\nu^{3}) .
$$

The expansion is that of $(2\pi\nu/|\Omega|)\,\mathbf 1^{\top}(I+2\pi\nu\mathcal G)^{-1}\mathbf 1$, the source's summation of the logarithmic series; the second-order coefficient depends on the zero-mean normalization of $G$. Configurations maximizing the capture rate to this order minimize $p$; for the unit disk the source finds rings optimal for small $N$.

## Depends on

None.

## Proof depends on

- [Free-space fundamental solution of the negative Laplacian](../../../../Analysis/potential-theory/green-s-identities-and-green-s-functions/free-space-fundamental-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Principal eigenvalue problem with small identical traps and Neumann outer boundary in a simply connected domain.
2. Neumann Green function, logarithmic singularity and zero-mean normalization.
3. Matched asymptotics giving the matrix form and the discrete energy p.
4. Optimal trap configurations in the unit disk.

## Sources

- [T. Kolokolnikov, M. S. Titcombe and M. J. Ward, *Optimizing the fundamental Neumann eigenvalue for the Laplacian in a domain with small traps*, European Journal of Applied Mathematics 16(2) (2005), 161-200.](https://doi.org/10.1017/S0956792505006145)
