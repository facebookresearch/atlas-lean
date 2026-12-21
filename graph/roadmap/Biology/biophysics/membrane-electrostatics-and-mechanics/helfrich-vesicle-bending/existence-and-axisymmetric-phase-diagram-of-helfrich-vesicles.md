# Existence of constrained Willmore–Helfrich minimizers and axisymmetric vesicle phases

For every prescribed isoperimetric reduced volume $v \in (0, 1)$, the Willmore functional attains its infimum over smoothly embedded spheres in $\mathbb{R}^3$ at a smooth minimizer with $W < 8\pi$, while axisymmetric stationary branches of the Helfrich equations exhibit prolate, oblate discocyte, and stomatocyte regimes.

**Theorem (Schygulla; axisymmetric phases: Seifert–Berndl–Lipowsky).** Let $A > 0$ and $V > 0$ satisfy the three-dimensional isoperimetric inequality $36\pi V^2 \le A^3$, defining the **reduced volume** (isoperimetric ratio)

$$
v = \frac{3\sqrt{4\pi}\, V}{A^{3/2}} \in (0, 1].
$$

**1. (Existence of smooth constrained spherical minimizers.)** For $c_0 = 0$ and every $v \in (0, 1)$, the Willmore functional $W(\Sigma) = \int_\Sigma H^2\, dA$ attains its infimum $\beta(v)$ over smoothly embedded spheres $\Sigma \subset \mathbb{R}^3$ of reduced volume $v$ at a smooth embedded sphere $\Sigma_v$ satisfying $\beta(v) = W(\Sigma_v) < 8\pi$, with $\beta$ continuous, strictly decreasing, and $\lim_{v \downarrow 0} \beta(v) = 8\pi$ (Schygulla 2012, Theorem 1 and Lemma 2.1).

**2. (Spherical endpoint and axisymmetric stationary branches.)** At $v = 1$, $\Sigma_1$ is a round sphere of radius $\sqrt{A/(4\pi)}$ (unique up to translation) with $\beta(1) = W(\Sigma_1) = 4\pi$ (Schygulla 2012, Section 1). Within the axisymmetric class, the numerical phase diagrams of the stationary Ou-Yang–Helfrich equations exhibit prolate, oblate biconcave (discocyte), stomatocyte, and pear-shaped branches as the reduced volume and spontaneous curvature vary (Seifert, Berndl, and Lipowsky 1991, Section V and Fig. 10).

## Depends on

- [Willmore functional and spherical lower bound for symmetric bilayers](willmore-functional-and-spherical-lower-bound.md)
- [Ou-Yang–Helfrich shape equation and the second variation of a spherical vesicle](../ou-yang-helfrich-shape-equation-and-spherical-vesicle-instability-thre.md)

## Proof depends on

- [Willmore functional and spherical lower bound for symmetric bilayers](willmore-functional-and-spherical-lower-bound.md)
- [Ou-Yang–Helfrich shape equation and the second variation of a spherical vesicle](../ou-yang-helfrich-shape-equation-and-spherical-vesicle-instability-thre.md)

## Expansion

Expand this frontier vesicle-equilibrium theorem into modular analytical pieces:

1. **Strict energy upper bound $\beta(v) < 8\pi$ (Schygulla Lemma 2.1):** Construct explicit comparison surfaces realizing every reduced volume $v \in (0, 1)$ with Willmore energy strictly below the two-sphere threshold $8\pi$, ruling out neck-pinching degeneracy.
2. **Simon's ambient varifold compactness and regularity (Schygulla Theorem 1):** Establish compactness of minimizing sequences with $W < 8\pi$ in the varifold topology and prove smoothness of the constrained minimizer.
3. **Axisymmetric Euler–Lagrange ODE reduction (Seifert–Berndl–Lipowsky):** Derive the axisymmetric angle–arclength system for the Ou-Yang–Helfrich equation and analyze its prolate, oblate discocyte, and stomatocyte stationary branches.

## Sources

- J. Schygulla, "Willmore minimizers with prescribed isoperimetric ratio", *Archive for Rational Mechanics and Analysis* 203 (2012), 901–941, Section 1, Theorem 1 (arXiv:1103.0167v2 Theorem 1.1), and Lemma 2.1, [doi:10.1007/s00205-011-0465-4](https://doi.org/10.1007/s00205-011-0465-4).
- U. Seifert, K. Berndl, and R. Lipowsky, "Shape transformations of vesicles: phase diagram for spontaneous-curvature and bilayer-coupling models", *Physical Review A* 44 (1991), 1182–1202, Section V and Fig. 10, [doi:10.1103/PhysRevA.44.1182](https://doi.org/10.1103/PhysRevA.44.1182).
