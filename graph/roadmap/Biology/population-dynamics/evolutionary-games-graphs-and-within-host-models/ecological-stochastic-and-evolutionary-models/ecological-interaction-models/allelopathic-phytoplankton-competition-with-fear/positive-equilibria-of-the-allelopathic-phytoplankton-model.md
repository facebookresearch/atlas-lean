# Positive equilibria of the allelopathic phytoplankton model

This page concerns the coexistence equilibria of a planar competition model of a toxin-producing and a non-toxic phytoplankton species with a fear effect. It asks how they are located and when there is exactly one.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Theorem.** The positive equilibria are the points $(x, (1-x)/c)$ with $x \in (0,1)$ a root of the cubic

$$P(x) = (1+kx)\big(1 - x + acx + mx(1-x)\big) - c;$$

for $0 < c < 1$ and $0 < k < k^*$ there is exactly one, $E_{2*}$.

## Depends on

None.

## Proof depends on

None.

## Remarks

With $m_1 = 1 - ac - k$ and $m_2 = (2ack + ac - k - 1)/(1+k)$ the source tabulates when there are zero, one or two positive equilibria ($E_{1*}$ a saddle and $E_{2*}$ a stable node, merging into a saddle-node $E_{3*}$). Only the case stated above is part of this statement.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6), the cubic (20), Theorem 5 and Table 1 (Section 4).
