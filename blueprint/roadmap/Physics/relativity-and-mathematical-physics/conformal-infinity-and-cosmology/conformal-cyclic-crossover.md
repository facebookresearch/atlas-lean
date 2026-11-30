# Crossover surface in conformal cyclic cosmology

**Definition.** In Penrose's conformal cyclic cosmology, a crossover surface is a spacelike hypersurface $X$ of a Lorentzian manifold $(N, g)$ at which a past aeon $\hat g = \Pi^{-2} g$, solving the Einstein equations with $\Lambda > 0$ and having $X$ as its future conformal boundary, meets a future aeon $\check g = \Pi^2 g$, with $\Pi$ fixed by a further condition.

**Definition.** A CCC crossover datum is a tuple $(N, g, X, \Pi)$ where:

1. $(N, g)$ is a smooth time-oriented Lorentzian four-manifold;
2. $X \subset N$ is a connected embedded spacelike hypersurface that separates $N$ into a past part $N^{-}$ and a future part $N^{+}$;
3. $\Pi : N \to \mathbb{R}$ is smooth, $\Pi > 0$ on $N^{-}$, $\Pi < 0$ on $N^{+}$, $\Pi^{-1}(0) = X$, and $d\Pi \neq 0$ on $X$;
4. the past aeon $(N^{-}, \hat g)$, $\hat g = \Pi^{-2} g$, solves the Einstein equations with cosmological constant $\Lambda > 0$ and a stress-energy tensor that is trace-free near $X$ (conformally invariant matter), and $X$ is its future conformal boundary;
5. $\Pi$ satisfies a further condition that determines it from $\hat g$ up to a constant factor, so that the past aeon determines the future aeon $(N^{+}, \check g)$, $\check g = \Pi^{2} g$. The choice of this condition is part of the model and is left to the expansion.

Conditions 1–3 alone constrain only $\Pi$: any separating spacelike hypersurface with a defining function satisfies them, and $\check g$ is then arbitrary. Conditions 4 and 5 carry the content of the model. No field equation is imposed on the future aeon: its matter content is whatever the Einstein tensor of $\check g$ defines through the Einstein equations, and equality of its cosmological constant with $\Lambda$ may be used to fix the remaining constant factor in $\Pi$; it is not a further condition of this definition. The functions $\hat\Omega = \Pi^{-1}$ and $\check\omega = -\Pi$ are both defined on all of $N \setminus X$, where $\hat\Omega\, \check\omega = -1$; the past aeon uses $\hat g = \hat\Omega^2 g$ on $N^{-}$ and the future aeon $\check g = \check\omega^2 g$ on $N^{+}$. This relation between the two conformal factors, each extended off its own aeon through $\Pi$, is the form of Penrose's reciprocal hypothesis used by Tod; on $X$ itself $\hat\Omega$ is undefined and $\check\omega = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $X$ is spacelike and $d\Pi\ne0$ there, choose a connected neighbourhood $U\subset\{|\Pi|<b\}$ of $X$ on which $d\Pi$ is timelike. By the signs of $\Pi$ on the past and future sides, $T=-\Pi$ increases along every future-directed causal curve in $(U,g)$. Thus $T$ is a cosmic time function on $U$. With $\check g = T^2 g$ and $g$ smooth across $X$, the part $\{0 < T < b\}$ of $U$ therefore has a conformally regular initial singularity in the sense of [isotropic cosmological singularity](isotropic-cosmological-singularity.md), with $(U, g)$ as the regular spacetime of that page and $\Omega(T) = T$; whether $T$ extends to a cosmic time function on a larger region is not part of this definition. On the past side $\hat g = \Pi^{-2} g$ with $\Pi \to 0$ at $X$, so $X$ is a spacelike conformal boundary of $(N^{-}, \hat g)$ in Penrose's sense, of the kind a cosmology with positive cosmological constant has in the future; which geodesics of $\hat g$ reach it in finite parameter is not part of this definition. This node is to be broken down. A good expansion adds pages for the Einstein equation with cosmological constant and stress-energy, the conformal boundary of a spacetime (Penrose's conformal compactification) and its spacelike character for $\Lambda > 0$, trace-free (conformally invariant) matter, and the condition that fixes $\Pi$. Tod (Section 4) writes the equation for $\phi = \hat\Omega^{-1}$ in terms of the scalar curvature $s$ of $g$: with $s = 12H^2$, where $\Lambda = 3H^2$, it is Penrose's phantom-field equation, and Tod's own choice takes $s$ to be minus the scalar curvature of the metric on $X$, sets the second coefficient of the expansion of $\phi$ to zero (Penrose's delayed rest-mass hypothesis) and fixes the first through the Yamabe problem on a compact $X$; either is a candidate for condition 5. Tod then derives the matter content of the future aeon that these choices force. CCC is a speculative cosmological model: the claimed observational signatures are disputed in the literature, and nothing on this page depends on them.

## Sources

- K. P. Tod, "The equations of Conformal Cyclic Cosmology", General Relativity and Gravitation 47 (2015), 17; arXiv:1309.7248v2. https://doi.org/10.1007/s10714-015-1859-7
- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
