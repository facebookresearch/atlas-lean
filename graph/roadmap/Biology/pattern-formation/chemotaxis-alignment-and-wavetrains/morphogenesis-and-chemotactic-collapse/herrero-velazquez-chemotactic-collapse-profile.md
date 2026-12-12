# Herrero–Velázquez chemotactic collapse blow-up profile theorem

This node covers the finite-time blow-up profile theorem of M. A. Herrero and J. J. L. Velázquez (1996, 1997) for the two-dimensional parabolic–elliptic Patlak–Keller–Segel chemotaxis system on a disk $B_R(0) \subset \mathbb{R}^2$ (or $\mathbb{R}^2$):

$$
\partial_t u = \Delta u - \nabla \cdot (u \nabla v), \qquad -\Delta v = u - \bar{u} \quad (\text{or } -\Delta v = u \text{ on } \mathbb{R}^2).
$$

Beyond the critical mass threshold $M = \int u\,dx > 8\pi$ (where solutions blow up in finite time $T < \infty$), Herrero and Velázquez constructed explicit radially symmetric blow-up solutions that concentrate an exact quantized Dirac mass of $8\pi$ at the origin as $t \uparrow T$:

$$
u(t, x) \rightharpoonup 8\pi\,\delta_0 + f(x)\,dx \qquad (t \uparrow T),
$$

with a non-standard logarithmic self-similar inner collapse scale

$$
R(t) \sim C\,\sqrt{T - t}\,\exp\!\left(-\sqrt{\frac{|\ln(T - t)|}{2}}\right),
$$

resolving the core profile via matched asymptotic expansion around the steady radial soliton $U(y) = 8 / (1 + |y|^2)^2$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Radial cumulative-mass reduction of the 2D parabolic–elliptic Keller–Segel system and the exact stationary radial soliton $U(y) = 8 / (1 + |y|^2)^2$ of mass $8\pi$.
2. Matched asymptotic / spectral linearization around the rescaled soliton profile identifying the unstable radial eigenmode and logarithmic modulation scale $R(t) \sim C\sqrt{T-t}\exp(-\sqrt{|\ln(T-t)|/2})$.
3. Proof of existence of radially symmetric solutions concentrating an exact $8\pi\delta_0$ mass at $t = T$ with bounded regular background $f(x)$.

## Sources

- M. A. Herrero and J. J. L. Velázquez, "Singularity patterns in a chemotaxis model", *Mathematische Annalen* 306 (1996), 583–623.
- M. A. Herrero and J. J. L. Velázquez, "A blow-up mechanism for a chemotaxis model", *Annali della Scuola Normale Superiore di Pisa, Classe di Scienze* 24 (1997), 633–683.
