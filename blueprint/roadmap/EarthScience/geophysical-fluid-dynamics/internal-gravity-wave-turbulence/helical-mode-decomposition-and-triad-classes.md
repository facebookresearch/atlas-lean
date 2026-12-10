# Waleffe helical mode decomposition and triadic conservation

Every divergence-free three-dimensional periodic velocity field decomposes orthogonally into positive- and negative-helicity curl eigenmodes, partitioning all nonlinear Euler triad interactions into homochiral and heterochiral classes that each conserve energy and helicity individually.

**Theorem (Waleffe).** For every nonzero wavevector $k \in \mathbb{Z}^3 \setminus \{0\}$, the orthogonal complement $k^\perp \subset \mathbb{C}^3$ admits an orthonormal basis $\{h_+(k), h_-(k)\}$ of **helical eigenvectors** satisfying

$$
\mathrm{i} k \times h_s(k) = s |k| h_s(k), \qquad h_s(-k) = h_s^*(k), \qquad s \in \{+1, -1\}.
$$

Expanding a real divergence-free velocity field $\mathbf{u} \in L^2(\mathbb{T}^3; \mathbb{R}^3)$ with zero mean as $\widehat{\mathbf{u}}(k) = u_+(k) h_+(k) + u_-(k) h_-(k)$ yields:

1. **Diagonal energy and sign-indefinite helicity:** The total kinetic energy and kinetic helicity diagonalize as

$$
E = \frac{1}{2} \sum_{k \ne 0} \left( |u_+(k)|^2 + |u_-(k)|^2 \right), \qquad \mathcal{H} = \sum_{k \ne 0} |k| \left( |u_+(k)|^2 - |u_-(k)|^2 \right).
$$

2. **Detailed triadic conservation:** For any single wavevector triad $k + p + q = 0$ and sign triple $(s_k, s_p, s_q) \in \{\pm 1\}^3$, the truncated three-mode Euler ODE system preserves both the triadic energy $|u_{s_k}(k)|^2 + |u_{s_p}(p)|^2 + |u_{s_q}(q)|^2$ and the triadic helicity $s_k |k| |u_{s_k}(k)|^2 + s_p |p| |u_{s_p}(p)|^2 + s_q |q| |u_{s_q}(q)|^2$. Up to simultaneous sign reversal, the eight sign combinations fall into two classes: **homochiral** ($s_k = s_p = s_q$) and **heterochiral** (two equal signs and one opposite).

## Depends on

- [Moffatt's helicity conservation theorem for three-dimensional Euler flow](inviscid-three-dimensional-helicity-conservation.md)

## Proof depends on

- [Moffatt's helicity conservation theorem for three-dimensional Euler flow](inviscid-three-dimensional-helicity-conservation.md)

## Sources

- F. Waleffe, *The nature of triad interactions in homogeneous turbulence*, Phys. Fluids A 4(2) (1992), 350–363, Sections II–III, [DOI:10.1063/1.858309](https://doi.org/10.1063/1.858309).
- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Section 4.1, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001).
