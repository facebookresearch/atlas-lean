# Crossover surface in conformal cyclic cosmology

**Definition.** In Penrose's conformal cyclic cosmology, a crossover surface is a spacelike hypersurface $X$ of a Lorentzian manifold $(N, g)$ at which a past aeon $\hat g = \Pi^{-2} g$, solving the Einstein equations with $\Lambda > 0$ and having $X$ as its future conformal boundary, meets a future aeon $\check g = \Pi^2 g$. The datum includes a smooth bridging metric $g$ and a defining function $\Pi$ on both sides of $X$. The past-side prescription for $\Pi$ is not an evolution law for the future metric.

**Definition.** A CCC crossover datum is a tuple $(N, g, X, \Pi)$, with the bridging metric $g$ and defining function $\Pi$ both given on all of $N$, such that:

1. $(N, g)$ is a smooth time-oriented Lorentzian four-manifold;
2. $X \subset N$ is a connected embedded spacelike hypersurface that separates $N$ into a past part $N^{-}$ and a future part $N^{+}$;
3. $\Pi : N \to \mathbb{R}$ is smooth, $\Pi > 0$ on $N^{-}$, $\Pi < 0$ on $N^{+}$, $\Pi^{-1}(0) = X$, and $d\Pi \neq 0$ on $X$;
4. the past aeon $(N^{-}, \hat g)$, $\hat g = \Pi^{-2} g$, solves the Einstein equations with cosmological constant $\Lambda > 0$ and a stress-energy tensor that is trace-free near $X$, and $X$ is its future conformal boundary;
5. the model specifies a prescription for the past conformal factor. The restriction of $\Pi$ to $N^{-}$ must satisfy that prescription for $\hat g$ (with any remaining constant normalization specified separately). This is a condition on the supplied data, not a claim that a prescription always has a unique solution.

Given the datum, the future metric is $\check g=\Pi^2g$ on $N^{+}$. The past metric and the prescription alone do not determine it. For example, fix $\Pi$ and replace $g$ by $e^{2f}g$, where $f$ is smooth, nonzero and compactly supported in the interior of $N^{+}$. This preserves the past metric, the defining conditions and every derivative at $X$, but changes $\check g$ on the support of $f$. No independent field equation for $\check g$ is imposed here.

The functions $\hat\Omega = \Pi^{-1}$ and $\check\omega = -\Pi$ are both defined on all of $N \setminus X$, where $\hat\Omega\, \check\omega = -1$; the past aeon uses $\hat g = \hat\Omega^2 g$ on $N^{-}$ and the future aeon $\check g = \check\omega^2 g$ on $N^{+}$. This relation between the two conformal factors, each extended off its own aeon through $\Pi$, is the form of Penrose's reciprocal hypothesis used by Tod; on $X$ itself $\hat\Omega$ is undefined and $\check\omega = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $X$ is spacelike and $d\Pi\ne0$ there, choose a connected neighbourhood $U\subset\{|\Pi|<b\}$ of $X$ on which $d\Pi$ is timelike. By the signs of $\Pi$ on the past and future sides, $T=-\Pi$ increases along every future-directed causal curve in $(U,g)$. Thus $T$ is a cosmic time function on $U$. With $\check g = T^2 g$ and $g$ smooth across $X$, the part $\{0 < T < b\}$ of $U$ therefore has a conformally regular initial singularity in the sense of [isotropic cosmological singularity](isotropic-cosmological-singularity.md), with $(U, g)$ as the regular spacetime of that page and $\Omega(T) = T$; whether $T$ extends to a cosmic time function on a larger region is not part of this definition. On the past side $\hat g = \Pi^{-2} g$ with $\Pi \to 0$ at $X$, so $X$ is a spacelike conformal boundary of $(N^{-}, \hat g)$ in Penrose's sense, of the kind a cosmology with positive cosmological constant has in the future; which geodesics of $\hat g$ reach it in finite parameter is not part of this definition. This node is to be broken down. A good expansion adds pages for the Einstein equation with cosmological constant and stress-energy, the conformal boundary of a spacetime (Penrose's conformal compactification) and its spacelike character for $\Lambda > 0$, trace-free (conformally invariant) matter, and the rule that chooses $\Pi$. Tod's Eqs. (1)–(3) use the same bridging metric and reciprocal conformal factors. In Sections 4 and 7 he continues a near-boundary expansion of the past metric and chooses coefficients of the expansion of $\phi=\hat\Omega^{-1}$. In his construction, the delayed rest-mass condition sets the second coefficient to zero, and a Yamabe prescription chooses the first for a compact crossover. The resulting matter calculation is to the first two orders in post-bang time, not a uniqueness theorem for a smooth continuation to all of $N^+$. Conformal cyclic cosmology is a proposed physical model, not an observational conclusion of this definition.

## Sources

- K. P. Tod, "The equations of Conformal Cyclic Cosmology", General Relativity and Gravitation 47 (2015), 17; arXiv:1309.7248v2, Section 1, eqs. (1)–(3) (bridging metric and reciprocal hypothesis), Section 4, eqs. (12)–(15) (the formal expansion of $\phi$ and the prescription), and Sections 5–7 (the post-bang matter content to the first two orders). https://doi.org/10.1007/s10714-015-1859-7
- S. W. Goode and J. Wainwright, "Isotropic singularities in cosmological models", Classical and Quantum Gravity 2 (1985), 99–115. https://doi.org/10.1088/0264-9381/2/1/010
