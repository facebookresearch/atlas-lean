# Local spherical mass of a terminal accuracy cap

Let $\sigma_d$ be uniform probability on the unit sphere in $\mathbb R^d$, $d\ge1$, viewed as an ambient measure. Write $B(z,r)$ for the **closed** Euclidean ball. For all $y,z\in\mathbb R^d$, $\varepsilon,r>0$, and integers $a\ge0$ with $2a\le d-1$,

$$
\sigma_d\bigl(B(y,\varepsilon)\cap B(z,r)\bigr)
\le 3\cdot4^d\,\varepsilon^a r^a.
$$

In particular, for a fixed unit estimate $y$, the same bound holds if the first ball is replaced by the angular success event $\arccos\langle y,s\rangle\le\varepsilon$: the chord length is no greater than the angle in radians. This local estimate retains the test radius $r$, which is needed when a later block selects an output state.

## Depends on

- [Sphere Law](sphere-law.md)
- [Angular Error](angular-error.md)

## Proof depends on

## Proof sketch

The spherical mass of any ambient ball of radius $u>0$ is at most $3\cdot4^d u^k$ for integers $0\le k\le d-1$. Apply this with $k=2a$ to the smaller of the two balls and use $\min(r,\varepsilon)^{2a}\le r^a\varepsilon^a$.

## Sources

- [Ambient ball estimate, intersection estimate `terminal_cap_mass`, and chord–angle comparison](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Sphere.lean#L138-L193)
- [Terminal cap as a continuation weight](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Caps.lean#L26-L45)
- [*Memory and precision in noiseless Gaussian regression*, Lemma 2.1, pp. 6–7 (sphere-centered formulation)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=6)
