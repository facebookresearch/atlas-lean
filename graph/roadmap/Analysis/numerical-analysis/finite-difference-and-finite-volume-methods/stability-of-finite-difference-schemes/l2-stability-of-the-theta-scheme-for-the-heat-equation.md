# ℓ² stability of the θ-schemes for the heat equation

Let $N \ge 2$, $h = 1/N$, and let $\Delta_h$ be the [five-point Laplacian](../numerical-boundary-value-problems/five-point-laplacian.md) acting on mesh functions on $\Omega_h$ that vanish on $\Gamma_h$, with the norm $\|v\|_h = \bigl(h^2 \sum_{m,n=1}^{N-1} |v_{mn}|^2\bigr)^{1/2}$. For $\theta \in [0, 1]$ and a time step $k > 0$, the θ-scheme for $u_t = \Delta u$ on the unit square with homogeneous Dirichlet data,

$$\frac{U^{j+1} - U^j}{k} = \theta\, \Delta_h U^{j+1} + (1 - \theta)\, \Delta_h U^j ,$$

is $U^{j+1} = G_\theta U^j$ with $G_\theta = (I - \theta k \Delta_h)^{-1}(I + (1 - \theta) k \Delta_h)$. Let $\lambda_{\max} = \frac{8}{h^2}\sin^2\frac{(N-1)\pi h}{2} < \frac{8}{h^2}$ be the largest eigenvalue of $-\Delta_h$. Then $\|G_\theta^j\|_h = \rho(G_\theta)^j$ for all $j$, and:

1. for $\theta \in [\tfrac12, 1]$, $\|U^j\|_h \le \|U^0\|_h$ for all $j$, every $k > 0$ and every $h$;
2. for $\theta \in [0, \tfrac12)$, $\|G_\theta\|_h \le 1$ if and only if $(1 - 2\theta)\, k\, \lambda_{\max} \le 2$, which holds in particular when $(1 - 2\theta)\, k \le h^2/4$; for $(1 - 2\theta)k\lambda_{\max} > 2$ the norms $\|G_\theta^j\|_h$ grow geometrically.

The eigenvectors $\varphi_m(x)\varphi_n(y)$ of $-\Delta_h$, with eigenvalues $\lambda_{mn} = \frac{4}{h^2}\bigl(\sin^2\frac{m\pi h}{2} + \sin^2\frac{n\pi h}{2}\bigr)$, are eigenvectors of the symmetric operator $G_\theta$ with eigenvalues $\mu_{mn} = \frac{1 - (1-\theta)k\lambda_{mn}}{1 + \theta k \lambda_{mn}}$. Always $\mu_{mn} < 1$, and $\mu_{mn} \ge -1$ exactly when $(1 - 2\theta)k\lambda_{mn} \le 2$. The explicit scheme ($\theta = 0$) is stable for $k \le h^2/4$, the implicit Euler scheme ($\theta = 1$) and the Crank–Nicolson scheme ($\theta = \tfrac12$) for all $k$.

## Depends on

- [Five-point Laplacian](../numerical-boundary-value-problems/five-point-laplacian.md)

## Proof depends on

- [Eigenvectors of the one-dimensional discrete Dirichlet Laplacian](../numerical-boundary-value-problems/eigenvectors-of-the-one-dimensional-discrete-dirichlet-laplacian.md)

## Related topics

- [Monotone explicit schemes as convex combinations (discrete maximum principle)](../remaining-clauses-of-monotone-explicit-schemes-as-convex-com.md): the maximum-norm counterpart, under $\mu(1 - \theta) \le \frac12$ in one dimension.
- [The θ-method](../../numerical-odes/euler-method/is-theta-method-run.md): the same time discretization for ordinary differential equations.

## Sources

- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, version prepared for 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 5, Section 1: the forward-centered scheme and Theorem 5.1 (maximum-norm convergence $O(k + h^2)$ under $k \le h^2/4$), the backward-centered scheme (5.7)–(5.8), Section 1.3 (Fourier analysis: $G = I + k\Delta_h$ is $L^2$ stable if and only if its spectral radius is at most $1$, which the notes show holds when $k \le h^2/4$ (exactly when $k\lambda_{\max} \le 2$, as this page computes), and the backward-centered operator for all $k$; the notes print it as $(I + k\Delta_h)^{-1}$, which should read $(I - k\Delta_h)^{-1}$) and Section 1.4 (Crank–Nicolson, unconditionally $L^2$ stable). The general θ is the same eigenvalue computation, derived here. <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 3.5, the amplification factor (3.5.35) of the Crank–Nicolson model of $u_t = u_{xx}$. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
