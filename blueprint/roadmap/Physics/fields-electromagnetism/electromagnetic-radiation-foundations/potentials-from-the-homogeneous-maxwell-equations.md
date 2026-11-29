# Fields obeying the homogeneous Maxwell equations on all of space and time have potentials

On $\mathbb R \times \mathbb R^3$, smooth fields with $\nabla\cdot B = 0$ and $\nabla\times E = -\partial_t B$ are of the form $E = -\nabla\phi - \partial_t A$, $B = \nabla\times A$; on a region that is not simply connected this can fail, as for a magnetic monopole field.

Let $n \ge 2$ and $E, B : \mathbb R \times \mathbb R^3 \to \mathbb R^3$ be of class $C^n$, with

$$\nabla\cdot B = 0, \qquad \nabla\times E + \frac{\partial B}{\partial t} = 0$$

everywhere. Then there are $\phi \in C^{n-1}(\mathbb R \times \mathbb R^3)$ and $A \in C^{n-1}(\mathbb R \times \mathbb R^3; \mathbb R^3)$ with

$$E = -\nabla\phi - \frac{\partial A}{\partial t}, \qquad B = \nabla\times A .$$

Any two such pairs differ by a gauge transformation $(\phi - \partial_t\chi,\ A + \nabla\chi)$ with $\chi$ of class $C^{n-1}$, up to adding a function of $t$ alone to $\phi$ and correcting $\chi$ accordingly. The converse holds on every domain: potentials of class $C^2$ give fields obeying both equations.

The global statement uses that $\mathbb R^3$ is star-shaped. On $U = \mathbb R^3 \setminus \{0\}$, the static field $B(x) = g\,x/|x|^3$ with $g \ne 0$ has $\nabla\cdot B = 0$ on $U$, but no $C^1$ field $A$ on $U$ has $\nabla\times A = B$, because the flux of $B$ through the unit sphere is $4\pi g \ne 0$ while the flux of a curl through a closed surface in $U$ vanishes. On any open set, potentials exist locally, on every ball contained in it.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is a formalization task. A complete version states both directions, the gauge freedom, and the counterexample.

- Existing Lean: the converse direction is in Physlib, [`Electromagnetism.ThreeDimension.gaussLawMagnetic`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean#L72) and [`Electromagnetism.ThreeDimension.faradayLaw`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/ThreeDimension/MaxwellEquations.lean#L86), for smooth potentials. The time-dependent Poincaré lemmas [`Space.exists_curl_of_div_zero_time_dependent`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/SpaceAndTime/Space/Derivatives/Curl.lean#L565) and [`Space.exists_grad_of_curl_zero_time_dependent`](https://github.com/leanprover-community/physlib/blob/044fec03c76fa14d51aa542517618eeb2151d4e4/Physlib/SpaceAndTime/Space/Derivatives/Curl.lean#L709) are in Physlib after the revision Atlas pins.
- Acceptance: the statement takes the fields, not a potential, as data; it records the loss of one derivative or proves that none is lost; and the counterexample is a separate statement on $\mathbb R^3 \setminus \{0\}$, whose proof needs the vanishing flux of a curl through the unit sphere, a consequence of the Kelvin–Stokes theorem.

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 5, “Electromagnetism and Relativity”](https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf), Section 5.3, “Gauge potentials and the electromagnetic tensor”.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 18-6, Eqs. (18.16)–(18.20); free online edition, California Institute of Technology, [Chapter 18](https://www.feynmanlectures.caltech.edu/II_18.html).
