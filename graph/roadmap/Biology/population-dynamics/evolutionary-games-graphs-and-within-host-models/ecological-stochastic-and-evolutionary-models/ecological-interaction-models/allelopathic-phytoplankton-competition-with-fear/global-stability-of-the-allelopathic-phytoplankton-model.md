# Global stability of the allelopathic phytoplankton model

This page concerns a planar competition model of a toxin-producing and a non-toxic phytoplankton species with a fear effect. It asks whether the model has periodic orbits and when its coexistence equilibrium attracts every positive solution.

**Model.** A toxin-producing phytoplankton species $x$ competes with a non-toxic species $y$. The non-toxic species' growth is reduced by fear of the toxic one (factor $1/(1+kx)$) and by allelopathic toxin release (term $mxy$). In nondimensional form, with all parameters positive,

$$\frac{dx}{dt} = bx(1 - x - cy), \qquad \frac{dy}{dt} = y\Big(\frac{1}{1+kx} - y - ax - mxy\Big),$$

where $c$ and $a$ are interspecific competition coefficients, $k$ the fear level and $m$ the toxin release rate. Boundary equilibria are $E_0 = (0,0)$, $E_1 = (1,0)$ and $E_2 = (0,1)$. Let $k^* = 1/a - 1$ (so $y$ can invade $E_1$ iff $k < k^*$, i.e. $\frac{1}{1+k} > a$) and note $x$ can invade $E_2$ iff $c < 1$.

**Coexistence equilibrium.** For $0 < c < 1$ and $0 < k < k^*$ the system has exactly one positive equilibrium, denoted $E_{2*}$ ([Positive equilibria of the allelopathic phytoplankton model](positive-equilibria-of-the-allelopathic-phytoplankton-model.md)).

**Theorem.** There are no limit cycles in the open positive quadrant (Bendixson–Dulac with $B = 1/(xy)$), and the positive equilibrium $E_{2*}$ is globally asymptotically stable when $0 < c < 1$ and $0 < k < k^*$.

## Depends on

- [Positive equilibria of the allelopathic phytoplankton model](positive-equilibria-of-the-allelopathic-phytoplankton-model.md)

## Proof depends on

- [Positivity, boundedness and permanence of the allelopathic phytoplankton model](positivity-boundedness-and-permanence-of-the-allelopathic-phytoplankton-model.md)
- [Boundary equilibria of the allelopathic phytoplankton model](boundary-equilibria-of-the-allelopathic-phytoplankton-model.md)
- [Positive equilibria of the allelopathic phytoplankton model](positive-equilibria-of-the-allelopathic-phytoplankton-model.md)

## Sources

- Shangming Chen, Fengde Chen, Vaibhava Srivastava and Rana D. Parshad, "Dynamical Analysis of an Allelopathic Phytoplankton Model with Fear Effect", Qualitative Theory of Dynamical Systems 23 (2024), 189, <https://doi.org/10.1007/s12346-024-01047-3>; numbering as in arXiv:2309.08383: the nondimensional model (6), Lemma 2 and Theorems 6–7 (Section 5).
