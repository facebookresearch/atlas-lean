# Normal variations of a closed vesicle

Let $S$ be the smooth closed boundary of a vesicle with outward unit normal $N$. A normal displacement has velocity $uN$ for a smooth real function $u$ on $S$. Use the family

$$
X_t(x)=x+t u(x)N(x),\qquad S_t=X_t(S),
$$

for $t$ near zero with $X_t$ an embedding. For a surface functional $J$, write $\delta J[u]$ and $\delta^2 J[u]$ for the first and second derivatives of $t\mapsto J(S_t)$ at zero, respectively, when they exist. For a scalar field on the moving surface, take the derivative at $X_t(x)$ with $x$ fixed.

In the unrestricted problem every such $u$ is a test speed. The linearized fixed-volume test class consists of the speeds with $\delta V[u]=0$, and the linearized fixed-area class of those with $\delta A[u]=0$, where $V$ is the enclosed volume and $A$ the total area. These are conditions at zero, not constraints on the whole family.

## Remarks

The source's claims beyond the statement above.

Capovilla and Guven (§6, Eq. (72), manuscript p. 13) give the volume variation for a normal speed $u$ as $\delta V[u]=\int_S u\,dA$, with $dA$ the area element. For their Eq. (70), p. 12, see the [area variation](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/minimal-surfaces/area-variation.md) with empty boundary; their curvature trace is $-2H$ in the convention $H=\tfrac12\operatorname{tr}(-dN)$.

## Depends on

- [Vesicle surface, area and enclosed volume](helfrich-free-energy.md)
- [Surface variations and their velocity](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/minimal-surfaces/area-variation.md)
- [Orientation and unit normal of an embedded surface](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/orientation-of-an-embedded-surface.md)
- [Derivative with respect to a real parameter](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Sources

- R. Capovilla and J. Guven, [*Second variation of the Helfrich-Canham Hamiltonian and reparametrization invariance*](https://arxiv.org/abs/cond-mat/0405655v1), J. Phys. A: Math. Gen. 37 (2004), 5983, §§2–3, manuscript p. 5, Eqs. (17)–(20) for the constraints and the linear displacement family; §6, pp. 12–13, Eqs. (69)–(70) and (72) for the area and volume variations.
- Z. C. Tu, [*Geometry of membranes*](https://arxiv.org/abs/1106.2370v2), J. Geom. Symmetry Phys. 24 (2011), §2.3, p. 51, Eq. (15); §3.1, p. 52, the fixed-area and fixed-volume constraints and their multipliers in Eq. (19).
- Z. C. Tu and Z. C. Ou-Yang, [*Elastic theory of low-dimensional continua and its applications in bio- and nano-structures*](https://arxiv.org/abs/0706.0001v2), J. Comput. Theor. Nanosci. 5 (2008), Appendix B, p. 443, Eq. (B1) with $\Omega_1=\Omega_2=0$ and $\Omega_3=u$; §III.B.2, p. 431, the unrestricted normal displacement in Eq. (82). The linearized test classes specify the meaning of constraints here; they are not hypotheses of Eq. (82).
