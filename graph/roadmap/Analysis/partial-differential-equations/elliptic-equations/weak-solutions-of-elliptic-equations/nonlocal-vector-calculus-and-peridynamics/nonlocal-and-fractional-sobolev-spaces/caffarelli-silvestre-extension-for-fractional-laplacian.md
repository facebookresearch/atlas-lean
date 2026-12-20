# Caffarelli–Silvestre extension for the fractional Laplacian

The nonlocal fractional Laplacian $(-\Delta)^s u$ on $\mathbb{R}^d$ ($0 < s < 1$) is realized as the weighted Dirichlet-to-Neumann map of a local degenerate elliptic equation $\operatorname{div}_{x,y}(y^{1-2s}\nabla_{x,y} U) = 0$ in the upper half-space $\mathbb{R}^d \times (0, \infty)$.

Let $d \ge 1$, let $s \in (0, 1)$, and set $a = 1 - 2s \in (-1, 1)$. Define the weighted Sobolev space $\dot{H}^1(\mathbb{R}^{d+1}_+; y^a)$ of measurable functions $U : \mathbb{R}^d \times (0, \infty) \to \mathbb{R}$ with weak gradient $\nabla_{x,y} U$ satisfying

$$
\int_0^\infty \int_{\mathbb{R}^d} y^{1-2s} |\nabla_{x,y} U(x, y)|^2 \,dx\,dy < \infty.
$$

Let $\dot{H}^s(\mathbb{R}^d)$ denote the homogeneous fractional Sobolev space with finite seminorm $[u]_{H^s(\mathbb{R}^d)}$. For every $u \in \dot{H}^s(\mathbb{R}^d)$ (in particular, every $u \in \mathcal{S}(\mathbb{R}^d)$), there exists a unique weak solution $U \in \dot{H}^1(\mathbb{R}^{d+1}_+; y^{1-2s})$ to the degenerate elliptic boundary-value problem

$$
\operatorname{div}_{x,y}\bigl(y^{1-2s} \nabla_{x,y} U(x, y)\bigr) = 0 \quad \text{in } \mathbb{R}^d \times (0, \infty), \qquad U(x, 0) = u(x) \quad \text{on } \mathbb{R}^d,
$$

given explicitly by convolution in $x$ with the fractional Poisson kernel

$$
P_s(x, y) = c_{d,s} \frac{y^{2s}}{(|x|^2 + y^2)^{(d + 2s)/2}}, \qquad c_{d,s} = \frac{\Gamma((d + 2s)/2)}{\pi^{d/2}\,\Gamma(s)}.
$$

Moreover, $U$ minimizes the weighted Dirichlet energy over all extensions with trace $u$, satisfies the energy identity

$$
d_s \int_0^\infty \int_{\mathbb{R}^d} y^{1-2s} |\nabla_{x,y} U(x, y)|^2 \,dx\,dy = \frac{C_{d,s}}{2} [u]_{H^s(\mathbb{R}^d)}^2, \qquad d_s = 2^{2s-1} \frac{\Gamma(s)}{\Gamma(1-s)},
$$

and recovers the fractional Laplacian as the weighted conormal derivative

$$
(-\Delta)^s u(x) = - d_s \lim_{y \to 0^+} y^{1-2s} \partial_y U(x, y)
$$

in the distributional sense (and pointwise for $u \in \mathcal{S}(\mathbb{R}^d)$).

## Depends on

- [Equivalence of integral and Fourier fractional Laplacians](fractional-laplacian-integral-and-fourier-equivalence.md)

## Proof depends on

- [Equivalence of integral and Fourier fractional Laplacians](fractional-laplacian-integral-and-fourier-equivalence.md)
- [Fourier inversion formula](../../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

A complete breakdown of this frontier node should separate the following sub-results:

1. Definition of the $A_2$-Muckenhoupt weighted Sobolev space $\dot{H}^1(\mathbb{R}^{d+1}_+; y^{1-2s})$ and trace theorem into $\dot{H}^s(\mathbb{R}^d)$.
2. Fourier-mode ODE reduction in the vertical variable $y$ and identification of its decaying solution in terms of the modified Bessel function $K_s(|\xi| y)$.
3. Exact computation of the limiting constant $d_s = 2^{2s-1}\Gamma(s)/\Gamma(1-s)$ from the $z \to 0^+$ asymptotics of $z^s K_s(z)$.
4. Equivalence of the Fourier representation with the Poisson kernel $P_s(x, y)$ and variational minimization of the weighted Dirichlet integral.

## Sources

- [L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*, Comm. Partial Differential Equations 32(8) (2007), 1245–1260](https://doi.org/10.1080/03605300600987306), Sections 2 and 3.
- [P. R. Stinga, *User's guide to the fractional Laplacian and the method of semigroups*, De Gruyter, 2019, pp. 235–266](https://doi.org/10.1515/9783110571660-012), Section 4.
