# Permanence, global stability and bifurcations of an allelopathic phytoplankton model with a fear effect

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Theorem.**

1. Solutions with positive initial data stay positive and bounded; the system is permanent if $0 < k < k^*$ and $0 < c < 1$.
2. $E_0$ is a source. $E_1$ is a hyperbolic stable node for $k > k^*$ and a hyperbolic saddle for $0 < k < k^*$; $E_2$ is a hyperbolic stable node for $c > 1$ and a hyperbolic saddle for $0 < c < 1$.
3. The positive equilibria are the points $(x, (1-x)/c)$ with $x \in (0,1)$ a root of the cubic

    $$P(x) = (1+kx)\big(1 - x + acx + mx(1-x)\big) - c;$$

    for $0 < c < 1$ and $0 < k < k^*$ there is exactly one, $E_{2*}$.
4. There are no limit cycles in the open positive quadrant (Bendixson–Dulac with $B = 1/(xy)$), and the positive equilibrium $E_{2*}$ is globally asymptotically stable when $0 < c < 1$ and $0 < k < k^*$.
5. (Saddle-node bifurcation.) Let $E \in (0,1)$, $0 < k < k^*$, $c > 1$ and $c \ne \dfrac{E^3k^3 + 3E^2k^2 + 3Ek + 1}{3E^2k^2 + 3Ek + 1}$, and set

    $$m_{SN} = \frac{-E^2k^2 + 2Eck - 2Ek + c - 1}{E^2(E^2k^2 + 2Ek + 1)},$$

    $$a_1 = \frac{E^4k^2 - 2E^3k^2 + 2E^3k + 3E^2ck + E^2k^2 - 4E^2k - 2Eck + E^2 + 2Ec + 2Ek - 2E - c + 1}{cE^2(E^2k^2 + 2Ek + 1)},$$

    the values at which $P$ and $P'$ both vanish at $x = E$. If $a = a_1$ and $m_{SN} > m_1 = 1 - ac - k$, then, with $m$ as parameter, the system undergoes a saddle-node bifurcation of interior equilibria at $E_{3*} = (E, (1-E)/c)$ when $m = m_{SN}$.
6. (Space.) For the diffusive version on a bounded domain with Neumann conditions, solutions with nonnegative bounded initial data are global and classical, and spatially homogeneous data reproduce the ODE dynamics.

## Expansion

The invasion criteria at the single-species equilibria determine the boundary dynamics: fear lowers the intrinsic growth of the non-toxic species from $1$ to $1/(1+kx)$, so strong fear ($k > k^*$) alone lets the toxic species exclude it, whereas the toxin term $mxy$ vanishes at $E_1$ and only shapes interior equilibria and the direction of the bifurcations. The interior nullcline intersection reduces to a cubic-type equation in $x$ whose discriminant structure produces the saddle-node. The Dulac function $1/(xy)$ gives divergence $-b/y - (1+mx)/x < 0$, excluding periodic orbits, so permanence plus a unique locally stable interior equilibrium gives global stability.

The source classifies more than this page states. At $k = k^*$ and at $c = 1$ the boundary equilibria are nonhyperbolic, attracting saddle-nodes or a nonhyperbolic saddle depending on $m$ relative to thresholds $m^*$ and $m^{**} = 1 - a - k$, and $E_2$ is a degenerate stable node at $c = 1$, $m = m^{**}$. With $m_1 = 1 - ac - k$ and $m_2 = (2ack + ac - k - 1)/(1+k)$ it tabulates when there are zero, one or two positive equilibria ($E_{1*}$ a saddle and $E_{2*}$ a stable node, merging into a saddle-node $E_{3*}$). It proves transcritical bifurcations at $E_1$ as $k$ crosses $k^*$ and at $E_2$ as $c$ crosses $1$ under conditions stated through an auxiliary function $u$ of its proofs, and shows numerically that at $m = m^{**}$ the bifurcation at $E_2$ becomes a pitchfork. For the diffusive model with a spatially varying fear function $k(x)$ it compares with constant-fear systems to obtain attraction to boundary or interior states. None of these is part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model and Theorems 1–7 (Sections 2–5), the transcritical, pitchfork and saddle-node bifurcation theorems (Section 6), and the reaction–diffusion results (Section 8).
