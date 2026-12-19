# Waleffe helical mode decomposition and triadic conservation

Every zero-mean divergence-free three-dimensional periodic velocity field decomposes orthogonally into positive- and negative-helicity curl eigenmodes, partitioning all nonlinear Euler triad interactions into four sign-triple classes (one homochiral, three heterochiral) that each conserve energy and helicity individually.

**Theorem (Waleffe).** Let $\mathbb{T}^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$ with Fourier convention $\mathbf{u}(x) = \sum_{k \in \mathbb{Z}^3 \setminus \{0\}} \widehat{\mathbf{u}}(k) e^{\mathrm{i} k \cdot x}$ where $\widehat{\mathbf{u}}(k) = (2\pi)^{-3} \int_{\mathbb{T}^3} \mathbf{u}(x) e^{-\mathrm{i} k \cdot x} \, d^3 x$. For every nonzero wavevector $k \in \mathbb{Z}^3 \setminus \{0\}$, the orthogonal complement $k^\perp \subset \mathbb{C}^3$ admits an orthonormal basis $\{h_+(k), h_-(k)\}$ of **helical eigenvectors** satisfying

$$
\mathrm{i} k \times h_s(k) = s |k| h_s(k), \qquad h_s(-k) = h_s^*(k), \qquad s \in \{+1, -1\}.
$$

Expanding a real zero-mean divergence-free velocity field $\mathbf{u} \in L^2(\mathbb{T}^3; \mathbb{R}^3)$ as $\widehat{\mathbf{u}}(k) = u_+(k) h_+(k) + u_-(k) h_-(k)$ yields:

1. **Diagonal energy ($L^2$) and sign-indefinite helicity ($H^1$):** The total kinetic energy converges in $L^2(\mathbb{T}^3; \mathbb{R}^3)$ and diagonalizes as

    $$
    E = \frac{1}{2} \int_{\mathbb{T}^3} |\mathbf{u}(x)|^2 \, d^3 x = \frac{(2\pi)^3}{2} \sum_{k \ne 0} \left( |u_+(k)|^2 + |u_-(k)|^2 \right).
    $$

    When $\mathbf{u}$ has additional regularity $\mathbf{u} \in H^1(\mathbb{T}^3; \mathbb{R}^3)$ (for example, smooth periodic fields; finite energy in $L^2$ alone does not ensure convergence of the helicity series), the total kinetic helicity converges absolutely and diagonalizes as

    $$
    \mathcal{H} = \int_{\mathbb{T}^3} \mathbf{u}(x) \cdot (\nabla \times \mathbf{u})(x) \, d^3 x = (2\pi)^3 \sum_{k \ne 0} |k| \left( |u_+(k)|^2 - |u_-(k)|^2 \right).
    $$

2. **Detailed triadic conservation and four helical classes:** For any single wavevector triad $k + p + q = 0$ ordered by $0 < |k| \le |p| \le |q|$ and sign triple $(s_k, s_p, s_q) \in \{\pm 1\}^3$, the truncated three-mode Euler ODE system preserves both the triadic energy $|u_{s_k}(k)|^2 + |u_{s_p}(p)|^2 + |u_{s_q}(q)|^2$ and the triadic helicity $s_k |k| |u_{s_k}(k)|^2 + s_p |p| |u_{s_p}(p)|^2 + s_q |q| |u_{s_q}(q)|^2$. Modulo simultaneous sign reversal $(s_k, s_p, s_q) \mapsto (-s_k, -s_p, -s_q)$, the eight sign triples form **four** helical interaction classes (Class I $(+, +, +)$, Class II $(-, +, +)$, Class III $(+, -, +)$, and Class IV $(+, +, -)$), which coarsen into one **homochiral** class (Class I, all signs equal) and three **heterochiral** classes (Classes II–IV, two equal signs and one opposite).

## Depends on

- [Moffatt's helicity conservation theorem for three-dimensional Euler flow](inviscid-three-dimensional-helicity-conservation.md)

## Proof depends on

- [Moffatt's helicity conservation theorem for three-dimensional Euler flow](inviscid-three-dimensional-helicity-conservation.md)

## Sources

- F. Waleffe, *The nature of triad interactions in homogeneous turbulence*, Phys. Fluids A 4(2) (1992), 350–363, Sections II–III, [DOI:10.1063/1.858309](https://doi.org/10.1063/1.858309).
- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Section 4.1 and Section 4.1.2, Fig. 18, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001) (author copy: [arXiv:1808.06186](https://arxiv.org/abs/1808.06186)).
