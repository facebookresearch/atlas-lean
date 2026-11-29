# Crossover surface in conformal cyclic cosmology

**Definition.** In Penrose's conformal cyclic cosmology, a crossover surface is a spacelike hypersurface $X$ of a Lorentzian manifold $(N, g)$ at which a past aeon with metric $\hat g = \Pi^{-2} g$ meets a future aeon with metric $\check g = \Pi^2 g$, where $\Pi$ is smooth, vanishes exactly on $X$, and has nonzero differential there.

**Definition.** A CCC crossover datum is a tuple $(N, g, X, \Pi)$ where:

1. $(N, g)$ is a smooth time-oriented Lorentzian four-manifold;
2. $X \subset N$ is a connected embedded spacelike hypersurface that separates $N$ into a past part $N^{-}$ and a future part $N^{+}$;
3. $\Pi : N \to \mathbb{R}$ is smooth, $\Pi > 0$ on $N^{-}$, $\Pi < 0$ on $N^{+}$, $\Pi^{-1}(0) = X$, and $d\Pi \neq 0$ on $X$.

The past aeon is $(N^{-}, \hat g)$ with $\hat g = \Pi^{-2} g$ and the future aeon is $(N^{+}, \check g)$ with $\check g = \Pi^{2} g$. The functions $\hat\Omega = \Pi^{-1}$ and $\check\omega = -\Pi$ are both defined on all of $N \setminus X$, where $\hat\Omega\, \check\omega = -1$; the past aeon uses $\hat g = \hat\Omega^2 g$ on $N^{-}$ and the future aeon $\check g = \check\omega^2 g$ on $N^{+}$. This relation between the two conformal factors, each extended off its own aeon through $\Pi$, is the form of Penrose's reciprocal hypothesis used by Tod; on $X$ itself $\hat\Omega$ is undefined and $\check\omega = 0$.

## Depends on

- [Isotropic cosmological singularity](isotropic-cosmological-singularity.md)

## Proof depends on

None.

## Expansion

Near $X$, $T = -\Pi$ is a time function on the future side, and $\check g = T^2 g$ with $g$ smooth across $X$, so the future aeon has a conformally regular initial singularity in the sense of [isotropic cosmological singularity](isotropic-cosmological-singularity.md) with $\Omega(T) = T$. On the past side $\hat g = \Pi^{-2} g$ with $\Pi \to 0$ at $X$, so $X$ is a spacelike conformal boundary of $(N^{-}, \hat g)$ in Penrose's sense, of the kind a cosmology with positive cosmological constant has in the future; which geodesics of $\hat g$ reach it in finite parameter is not part of this definition. Tod writes the field equations that CCC imposes on the two sides (Einstein equations with positive $\Lambda$ before $X$, the matter content after it, and the equations fixing $\Pi$ across $X$); these are the content a fuller page states. CCC is a speculative cosmological model: the claimed observational signatures are disputed in the literature, and nothing on this page depends on them.

## Sources

- K. P. Tod, "The equations of Conformal Cyclic Cosmology", General Relativity and Gravitation 47 (2015), 17; arXiv:1309.7248v2. https://doi.org/10.1007/s10714-015-1859-7
- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
