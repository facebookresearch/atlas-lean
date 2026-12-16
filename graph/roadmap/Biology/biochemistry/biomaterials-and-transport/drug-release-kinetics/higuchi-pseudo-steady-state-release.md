# Higuchi pseudo-steady-state release from a planar matrix

Let $A$, $C_s$, $D$ and $T$ be real numbers with $A > C_s > 0$, and let $h$ be a real function, continuous on $[0, T]$, with $h(0) = 0$ and $h(t) > 0$ for $t \in (0, T]$. Write $M(t) = (A - C_s/2)\,h(t)$, and suppose that $M$ is differentiable at every $t \in (0, T)$ with $M'(t) = D C_s / h(t)$. Then, for every $t \in [0, T]$,

$$
M(t) = \sqrt{(2 A - C_s) C_s D t}.
$$

In the planar case of the [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md), $h(t)$ is the depth of the dissolution front, $M(t)$ the cumulative drug released per unit area, and the two relations above are that model's mass balance and flux law.

## Remarks

The source's claims beyond the statement above. Mircioiu et al. (Section 3.1.2) give the formula as Higuchi's result when the dissolved concentration falls linearly across the depleted layer, from the solubility $C_s$ at the front to zero at the surface facing the sink, and the loading $A$ is far above $C_s$. Dash et al. (p. 219) list six assumptions behind Higuchi's model: a loading far above the solubility, one-dimensional diffusion with negligible edge effects, particles of drug small compared with the thickness of the system, no significant swelling or dissolution of the matrix, a constant diffusivity, and a release medium that always acts as a perfect sink.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): section "3.1.2. Steady-State Higuchi’s Moving Boundary Model", Eq. (29) ($M(t) = \sqrt{(2 A - C_s) C_s D t}$), the conclusion; the relations $M = (A - C_s/2)\,h$ and $dM/dt = D C_s/h$ are those of the model page, and the formula is derived here from them.
- S. Dash, P. N. Murthy, L. Nath and P. Chowdhury, "Kinetic modeling on drug release from controlled drug delivery systems", *Acta Poloniae Pharmaceutica – Drug Research* 67(3) (2010), 217–223, <https://ptfarm.pl/pub/File/Acta_Poloniae/2010/3/217.pdf>: section "Higuchi model" (p. 219), hypotheses (i)–(vi) and Eq. (7).
