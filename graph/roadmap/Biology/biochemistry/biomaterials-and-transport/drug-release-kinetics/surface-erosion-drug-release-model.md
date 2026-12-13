# Surface-erosion drug release model

In the constant-rate surface-erosion model of drug release, a uniformly loaded planar sheet, infinite cylinder, or sphere erodes exclusively at its outer boundary at constant normal recession speed, releasing drug strictly in proportion to the eroded volume.

**Definition.** Fix a positive characteristic dimension $a > 0$, a uniform initial drug concentration $C_0 > 0$, a constant normal surface recession speed $v > 0$, and a geometry exponent $n \in \{1, 2, 3\}$ corresponding to:

- $n = 1$: a symmetric planar sheet of initial thickness $2a$ (eroding from both faces, measured per unit area, with remaining volume $V(t) = 2 r(t)$);
- $n = 2$: an infinitely long cylinder of initial radius $a$ (measured per unit length, with remaining volume $V(t) = \pi r(t)^2$);
- $n = 3$: a sphere of initial radius $a$ (with remaining volume $V(t) = \frac{4}{3}\pi r(t)^3$).

Define the **exhaustion time** by

$$
t_f = \frac{a}{v} > 0.
$$

Under the **constant-rate surface-erosion model**, the remaining characteristic dimension at time $t \ge 0$ is

$$
r(t) = \max(a - v t, 0),
$$

and drug is released exclusively by surface removal from the uniform matrix, so the **cumulative released fraction** is

$$
\frac{M_t}{M_\infty} = 1 - \frac{V(t)}{V(0)} \qquad (t \ge 0).
$$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Surface-erosion release from a slab, cylinder or sphere](surface-erosion-release-from-slab-cylinder-and-sphere.md) evaluates $M_t / M_\infty = 1 - (1 - t/t_f)^n$ on $[0, t_f]$ and connects it to Hopfenberg's parameterization $t_f = C_0 a / k_0$.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, "Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems", *Pharmaceutics* 11(3) (2019), 140, <https://doi.org/10.3390/pharmaceutics11030140> (PMC6471682): sections "3.3. Erodible Polymers" (constant erosion rate $v = dl/dt$ and uniform initial concentration), "3.3.1. Kinetics of Release from a Sheet of Thickness 2l" (Eqs. (42)–(44)), "3.3.2. Kinetics of Release from a Sphere of Initial Radius r0" (Eqs. (45)–(46)), and "3.3.4. Empirical Surface Erosion Models" (Eq. (48), Hopfenberg geometry exponents $n = 1, 2, 3$).
- J. Li and D. J. Mooney, "Designing hydrogels for controlled drug delivery", *Nature Reviews Materials* 1 (2016), 16071, <https://doi.org/10.1038/natrevmats.2016.71> (PMC5898614): section "Controlled release through network degradation" (surface erosion versus bulk erosion).
