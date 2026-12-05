# Two-dimensional parabolic–elliptic Patlak–Keller–Segel system

The two-dimensional parabolic–elliptic Patlak–Keller–Segel (PKS) system couples cell diffusion and chemotactic drift up the gradient of a self-secreted attractant solving Poisson's equation $-\Delta v = u$, exhibiting scale-invariant competition between spreading and aggregation governed solely by total mass $M$.

**Definition.** Fix chemotactic sensitivity $\chi > 0$ and nonnegative initial cell density $u_0 \in L^1_+(\mathbb{R}^2)$ with positive total mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx > 0$.

1. **Whole-plane parabolic–elliptic PKS system:** For cell density $u(x, t) \ge 0$ and chemoattractant potential $v(x, t)$ on $\mathbb{R}^2 \times (0, T)$,

$$\partial_t u = \Delta u - \chi \nabla \cdot (u \nabla v), \qquad -\Delta v = u, \qquad u(\cdot, 0) = u_0,$$

where $v$ is fixed by the two-dimensional Newtonian logarithmic convolution

$$v(x, t) = -\frac{1}{2\pi} \int_{\mathbb{R}^2} \ln|x - y|\, u(y, t)\, dy.$$

2. **Bounded-domain Neumann variant:** On a smooth bounded domain $\Omega \subset \mathbb{R}^2$, the system replaces $-\Delta v = u$ by $-\Delta v + \alpha v = u$ (for $\alpha > 0$) or $-\Delta v = u - |\Omega|^{-1} M$ with homogeneous Neumann boundary conditions $\partial_\nu u = \partial_\nu v = 0$ on $\partial\Omega$.

Under the mass-preserving parabolic dilation $u_\lambda(x, t) = \lambda^2 u(\lambda x, \lambda^2 t)$ ($\lambda > 0$), the whole-plane PKS system is invariant, identifying $d = 2$ as the $L^1$-critical dimension.

## Depends on

- [Convergence of doubly parabolic Keller–Segel to parabolic–elliptic as $\tau \to 0$](../../nonlocal-taxis-and-its-local-limit/parabolic-elliptic-limit-of-keller-segel/convergence-of-doubly-parabolic-keller-segel-to-parabolic-elliptic-as-tau-to-zero.md)
- [Keller–Segel Turing instability criterion](../../turing-instability-with-cross-diffusion/keller-segel-turing-iff.md)

## Proof depends on

None.

## Sources

- E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation viewed as an instability", *Journal of Theoretical Biology* 26(3) (1970), 399–415. <https://doi.org/10.1016/0022-5193(70)90092-5>
- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616, Eqs. (1)–(2). <https://doi.org/10.1016/j.crma.2004.08.011>
