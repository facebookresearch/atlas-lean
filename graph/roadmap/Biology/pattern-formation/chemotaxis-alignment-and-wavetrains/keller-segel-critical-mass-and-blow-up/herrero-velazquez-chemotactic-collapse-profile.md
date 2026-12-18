# Herrero–Velázquez chemotactic collapse blow-up profile theorem

This node covers the chemotactic collapse theorems of M. A. Herrero and J. J. L. Velázquez (1996, 1997) for the two-dimensional Patlak–Keller–Segel system on a disk $B_R(0) \subset \mathbb{R}^2$ with homogeneous Neumann (no-flux) boundary conditions $\partial_\nu u = \partial_\nu v = 0$ on $\partial B_R$. For the parabolic–elliptic system, with chemotactic sensitivity normalized to $1$,

$$
\partial_t u = \Delta u - \nabla \cdot (u \nabla v), \qquad -\Delta v = u - \bar{u},
$$

where $\bar{u} = |B_R|^{-1} \int_{B_R} u\,dx$ is the spatial mean of $u$ (constant in time, since the Neumann conditions conserve the mass $\int_{B_R} u\,dx$; Herrero and Velázquez normalize $\bar{u} = 1$), the 1996 *Mathematische Annalen* paper (Theorem 1) proves the existence of radially symmetric solutions, constructed by matched asymptotics, that blow up at the origin in finite time $T < \infty$ and concentrate an exact quantized Dirac mass of $8\pi$ there as $t \uparrow T$:

$$
u(t, x) \rightharpoonup 8\pi\,\delta_0 + f(x)\,dx \qquad (t \uparrow T),
$$

with a non-standard logarithmic self-similar inner collapse scale

$$
R(t) \sim C\,\sqrt{T - t}\,\exp\!\left(-\sqrt{\frac{|\ln(T - t)|}{2}}\right),
$$

resolving the core profile via matched asymptotic expansion around the steady radial soliton $U(y) = 8 / (1 + |y|^2)^2$.

The 1997 *Annali della Scuola Normale Superiore di Pisa* paper proves the analogue for the fully parabolic system $\partial_t u = \Delta u - \chi\,\nabla \cdot (u \nabla v)$, $\Gamma\,\partial_t v = \Delta v + u - a v$ on $B_R$ with homogeneous Neumann boundary conditions, where $\Gamma, \chi, a > 0$: radial solutions that form a Dirac-delta singularity at the origin in finite time (Theorem 1.1), with the inner layer near the singularity described by stationary radial solutions (Theorem 1.2).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Radial cumulative-mass reduction of the 2D parabolic–elliptic Keller–Segel system and the exact stationary radial soliton $U(y) = 8 / (1 + |y|^2)^2$ of mass $8\pi$.
2. Matched asymptotic / spectral linearization around the rescaled soliton profile identifying the unstable radial eigenmode and logarithmic modulation scale $R(t) \sim C\sqrt{T-t}\exp(-\sqrt{|\ln(T-t)|/2})$.
3. Proof of existence of radially symmetric solutions concentrating an exact $8\pi\delta_0$ mass at $t = T$ with bounded regular background $f(x)$.

## Sources

- M. A. Herrero and J. J. L. Velázquez, "Singularity patterns in a chemotaxis model", *Mathematische Annalen* 306 (1996), 583–623.
- M. A. Herrero and J. J. L. Velázquez, "A blow-up mechanism for a chemotaxis model", *Annali della Scuola Normale Superiore di Pisa, Classe di Scienze* 24 (1997), 633–683.
