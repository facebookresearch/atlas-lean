# Discrete total variation and total-variation-diminishing (TVD) schemes

Total-variation-diminishing (TVD) finite-volume schemes prevent spurious oscillations near discontinuities by enforcing nonincreasing discrete total variation while permitting second-order accuracy away from extrema.

For a grid sequence $U = (U_j)_{j \in \mathbb{Z}}$ (or a periodic grid $j \in \mathbb{Z} / N\mathbb{Z}$), define its discrete total variation by

$$
\mathrm{TV}(U) = \sum_j |U_{j+1} - U_j|.
$$

A time-stepping scheme $U^{n+1} = \mathcal{H}(U^n)$ is total-variation-diminishing (TVD) if for every state $U^n$ of finite total variation,

$$
\mathrm{TV}(U^{n+1}) \le \mathrm{TV}(U^n).
$$

Harten's hierarchy for local, translation-invariant, constant-preserving conservative schemes orders the key nonoscillatory classes as

$$
\text{monotone} \subseteq \text{TVD} \subseteq \text{monotonicity-preserving},
$$

where a scheme is monotonicity-preserving if monotone data $U^n$ always produces monotone $U^{n+1}$ of the same sign. Unlike monotone schemes, nonlinear TVD schemes evade Godunov's first-order linear barrier by adapting their stencil near steep gradients.

## Depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)

## Proof depends on

- [Conservative three-point finite-volume scheme and discrete mass conservation](conservative-three-point-finite-volume-scheme.md)

## Sources

- [A. Harten, High resolution schemes for hyperbolic conservation laws, *J. Comput. Phys.* 49 (1983), 357–393](https://doi.org/10.1016/0021-9991(83)90136-5), Section 2, pp. 360–363.
- [R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Univ. Press, 2002](https://doi.org/10.1017/CBO9780511791253), Section 6.7, pp. 109–111.
