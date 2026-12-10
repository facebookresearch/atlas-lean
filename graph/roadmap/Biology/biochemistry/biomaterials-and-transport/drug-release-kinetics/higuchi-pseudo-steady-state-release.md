# Higuchi pseudo-steady-state release from a planar matrix

Under Higuchi's planar pseudo-steady-state moving-front model in the high-loading regime ($A\gg C_s>0$), with dispersed drug particles much smaller than the slab thickness, releasing into a perfect sink, the cumulative drug released per unit area satisfies $M(t) = \sqrt{(2 A - C_s) C_s D t}$ while the dissolution front remains inside the matrix.

**Setting.** Work in the planar matrix case of the [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md) with slab thickness $L > 0$, loading $A > C_s > 0$, diffusivity $D > 0$, and receding front $h : [0, T] \to [0, L)$ continuous on $[0, T]$ and continuously differentiable on $(0, T]$, with $h(0) = 0$ and $0 < h(t) < L$ for $t \in (0, T]$, so that $M(t) = (A - C_s/2) h(t)$ satisfies $M(0) = 0$ and $dM/dt = D C_s / h(t)$ on $(0, T]$.

**Theorem.** For every $t \in [0, T]$ (while the dissolution front satisfies $0 \le h(t) < L$),

$$
M(t) = \sqrt{(2 A - C_s) C_s D t}.
$$

## Depends on

- [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md)

## Proof depends on

- [Higuchi pseudo-steady-state moving-front release model](higuchi-moving-front-release-model.md)

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): section "3.1.2. Steady-State Higuchi’s Moving Boundary Model", Eq. (29) ($M(t) = \sqrt{(2 A - C_s) C_s D t}$).
- S. Dash, P. N. Murthy, L. Nath and P. Chowdhury, "Kinetic modeling on drug release from controlled drug delivery systems", *Acta Poloniae Pharmaceutica – Drug Research* 67(3) (2010), 217–223, <https://ptfarm.pl/pub/File/Acta_Poloniae/2010/3/217.pdf>: section "Higuchi model" (p. 219), hypotheses (i)–(vi) and Eq. (7).
