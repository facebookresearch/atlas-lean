# No limit cycles in allelopathic fear model

This page concerns periodic behavior in an allelopathic phytoplankton competition model with a fear effect: whether solutions with both species present can oscillate along a closed orbit.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $b$ is the ratio of the intrinsic growth rate of $x$ to that of $y$, $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. The open positive quadrant is $\{(x,y) : x > 0, y > 0\}$, and $B(x,y) = 1/(xy)$ is the Dulac function used with the Bendixson–Dulac criterion.

**Theorem.** There are no limit cycles in the open positive quadrant (Bendixson–Dulac with $B = 1/(xy)$).

## Expansion

The Dulac function $1/(xy)$ gives divergence $-b/y - (1+mx)/x < 0$, excluding periodic orbits.

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: Theorem 6 (Section 5).
