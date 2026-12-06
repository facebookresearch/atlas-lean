# Momentum-shell RG and Gaussian fixed-point scaling dimensions for phi^4 theory

Integrating out high-momentum modes $\Lambda/b < |k| \le \Lambda$ in the $d$-dimensional $O(N)$ $\phi^4$ model and rescaling yields exact Gaussian-fixed-point dimensions $y_r = 2$ and $y_u = 4 - d$, making $u$ relevant precisely for $d < 4$.

Let $d \ge 1$, $N \ge 1$, ultraviolet momentum cutoff $\Lambda > 0$, and rescaling factor $b > 1$. Consider the $N$-component Landau–Ginzburg–Wilson Euclidean action on modes $\hat{\phi}(k) \in \mathbb{C}^N$ supported in $|k| \le \Lambda$ (with $\hat{\phi}(-k) = \overline{\hat{\phi}(k)}$):

$$
S[\phi; r, u] = \int_{|k| \le \Lambda} \frac{d^d k}{(2\pi)^d}\, \frac{1}{2}\big(|k|^2 + r\big) |\hat{\phi}(k)|^2 + \frac{u}{4!} \int_{\mathbb{R}^d} d^d x\, \big(\|\phi(x)\|_2^2\big)^2,
$$

with $u \ge 0$. Decompose $\phi = \phi_< + \phi_>$ into slow modes ($|k| \le \Lambda / b$) and fast shell modes ($\Lambda / b < |k| \le \Lambda$), integrate out $\phi_>$, and rescale $k' = b k$, $\hat{\phi}'(k') = b^{-(d+2)/2} \hat{\phi}_<(k' / b)$ (fixing the coefficient of $|k'|^2$ to $1/2$).

**Theorem (Wilson–Kogut, 1974).**

1. (Gaussian fixed point.) The free massless theory $(r^*, u^*) = (0, 0)$ is an exact fixed point of the momentum-shell RG transformation for every $d \ge 1$ and $N \ge 1$.
2. (Exact tree-level scaling dimensions.) At $(r^*, u^*) = (0, 0)$, the linearized RG flow is upper-triangular on local polynomial operators $\int (\|\phi\|_2^2)^m\, d^d x$ (shell integration mixes higher monomials into lower ones, e.g. $u$ into $r$ at linear order) and acts diagonally on their Wick-ordered (normal-ordered) eigenoperators with exact eigenvalues $b^{y_{2m}}$ and scaling dimensions

$$
y_r = 2, \qquad y_u = 4 - d, \qquad y_{2m} = d - m(d - 2) \quad (m \ge 1),
$$

and field-coupling dimension $y_h = (d + 2) / 2$.
3. (Stability threshold at $d = 4$.) For $d > 4$, $y_u = 4 - d < 0$, so the quartic coupling $u$ is irrelevant and the Gaussian fixed point is infrared-stable on the critical surface. For $d < 4$, $y_u = 4 - d > 0$, so $u$ is relevant and destabilizes the Gaussian fixed point.

## Depends on

- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](../landau-ginzburg-and-critical-scaling/landau-ginzburg-functional-and-ornstein-zernike.md): Landau–Ginzburg $\phi^4$ continuum functional and Gaussian propagator
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): linearized RG scaling dimensions $y_i$

## Proof depends on

- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](../landau-ginzburg-and-critical-scaling/landau-ginzburg-functional-and-ornstein-zernike.md): Gaussian integration over the high-momentum shell $\Lambda/b < |k| \le \Lambda$
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): power-counting eigenvalue extraction under $k' = b k$

## Expansion

Expand into: (1) rigorous finite-volume UV-cutoff Gaussian measure on Fourier modes $|k| \le \Lambda$ on a periodic torus $\mathbb{T}_L^d$ and exact shell decomposition $\phi = \phi_< + \phi_>$; (2) Wick ordering $:(\phi^2)^m:$ with respect to the shell covariance proving upper-triangularity on monomials and diagonalization on Wick-ordered eigenoperators with eigenvalues $b^{y_{2m}}$; (3) thermodynamic limit $L \to \infty$ of the linearized shell-RG spectrum.

## Sources

- K. G. Wilson and J. Kogut, "The renormalization group and the $\epsilon$ expansion", *Physics Reports* 12 (1974), 75–199, §§4–6, [doi:10.1016/0370-1573(74)90023-4](https://doi.org/10.1016/0370-1573(74)90023-4).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 5, §5.1, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization Group*, CRC Press, 2018 (reprint of 1992 Addison-Wesley ed.), Chapter 12, §§12.1–12.3, [doi:10.1201/9780429493492](https://doi.org/10.1201/9780429493492).
