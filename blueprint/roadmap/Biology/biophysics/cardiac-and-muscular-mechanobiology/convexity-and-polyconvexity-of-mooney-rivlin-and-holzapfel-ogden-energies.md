# Polyconvexity of Mooney–Rivlin and convexity versus non-polyconvexity of the Holzapfel–Ogden shear coupling

Mooney–Rivlin energy ($C_1 > 0, C_2 \ge 0$) and the decoupled isotropic-plus-fiber part of the Holzapfel–Ogden (2009) myocardial energy are polyconvex in $\mathbf{F}$; the full eight-parameter Holzapfel–Ogden energy is convex in $\mathbf{C}$ on $\operatorname{Sym}^+_3$, whereas its shear coupling $I_{8fs}^2$ fails rank-one convexity and hence polyconvexity in $\mathbf{F}$.

**Theorem.** Let $(\mathbf{f}_0, \mathbf{s}_0, \mathbf{n}_0)$ be an orthonormal basis of $\mathbb{R}^3$.

**1. (Polyconvexity of Mooney–Rivlin.)** For $C_1 > 0$ and $C_2 \ge 0$, using $I_1 = |\mathbf{F}|_F^2$ and $I_2 = |\operatorname{cof}\mathbf{F}|_F^2$ on $\mathrm{SL}_3(\mathbb{R})$, the Mooney–Rivlin energy $W_{\mathrm{MR}}(\mathbf{F}) = C_1(|\mathbf{F}|_F^2 - 3) + C_2(|\operatorname{cof}\mathbf{F}|_F^2 - 3)$ is polyconvex on $\mathbb{M}^3_+$.

**2. (Polyconvexity of decoupled terms and $\mathbf{C}$-convexity of Holzapfel–Ogden.)** For strictly positive parameters $a, b, a_f, b_f, a_s, b_s, a_{fs}, b_{fs} > 0$:

- $\Psi_{\mathrm{HO}}(\mathbf{C}) \ge 0$ for all $\mathbf{C} \in \operatorname{Sym}^+_3$ with $\det\mathbf{C} = 1$, vanishing if and only if $\mathbf{C} = \mathbf{I}$ (since $I_1 = \operatorname{tr}\mathbf{C} \ge 3(\det\mathbf{C})^{1/3} = 3$ with equality iff $\mathbf{C} = \mathbf{I}$);
- the decoupled energy $\Psi_{\mathrm{HO}}^{\mathrm{dec}}(\mathbf{F}) = \frac{a}{2b}(e^{b(I_1-3)}-1) + \sum_{i\in\{f,s\}}\frac{a_i}{2b_i}(e^{b_i\langle I_{4i}-1\rangle_+^2}-1)$ is convex in $\mathbf{F}$ (hence polyconvex on $\mathbb{M}^3_+$);
- the full energy $\Psi_{\mathrm{HO}}(\mathbf{C})$ is convex (though not strictly convex, since $\Psi_{\mathrm{HO}}(\mathbf{I} + t(\mathbf{f}_0\otimes\mathbf{n}_0 + \mathbf{n}_0\otimes\mathbf{f}_0)) \equiv 0$ for $|t| < 1$) as a function of $\mathbf{C} \in \operatorname{Sym}^+_3$.

**3. (Non-rank-one-convexity and non-polyconvexity of $I_{8fs}^2$ in $\mathbf{F}$.)** Taking $\mathbf{f}_0 = \mathbf{e}_1$, $\mathbf{s}_0 = \mathbf{e}_2$, $\mathbf{F}_0 = \mathbf{I} + \frac{1}{2}\mathbf{e}_1\otimes\mathbf{e}_2$ ($\det\mathbf{F}_0 = 1$), and the rank-one perturbation

$$
\mathbf{F}(t) = \mathbf{F}_0 + t\, \mathbf{e}_3 \otimes \frac{\mathbf{e}_1 - \mathbf{e}_2}{\sqrt{2}} \qquad (t \in \mathbb{R}),
$$

one has $\det\mathbf{F}(t) \equiv 1$ for all $t \in \mathbb{R}$ and $I_{8fs}(\mathbf{F}(t))^2 = \bigl(\frac{1}{2} - \frac{1}{2} t^2\bigr)^2$, giving

$$
\left.\frac{d^2}{dt^2}\right|_{t=0} I_{8fs}\bigl(\mathbf{F}(t)\bigr)^2 = -1 < 0, \qquad \left.\frac{d^2}{dt^2}\right|_{t=0} \Bigl(\exp\bigl[b_{fs} I_{8fs}(\mathbf{F}(t))^2\bigr] - 1\Bigr) = -b_{fs}\, e^{b_{fs}/4} < 0.
$$

Thus neither $I_{8fs}^2$ nor $\exp(b_{fs} I_{8fs}^2) - 1$ is rank-one convex on $\mathbb{M}^3_+$ (or $\mathrm{SL}_3(\mathbb{R})$), and hence neither is polyconvex.

## Depends on

- [Mooney–Rivlin incompressible hyperelastic strain-energy function](mooney-rivlin-incompressible-hyperelastic-strain-energy.md)
- [Ball polyconvexity and coercivity of three-dimensional stored-energy functions](ball-polyconvexity-and-coercivity-of-hyperelastic-energies.md)
- [Holzapfel–Ogden orthotropic strain-energy function for passive myocardium](holzapfel-ogden-orthotropic-myocardial-strain-energy.md)

## Proof depends on

- [Mooney–Rivlin incompressible hyperelastic strain-energy function](mooney-rivlin-incompressible-hyperelastic-strain-energy.md)
- [Ball polyconvexity and coercivity of three-dimensional stored-energy functions](ball-polyconvexity-and-coercivity-of-hyperelastic-energies.md)
- [Holzapfel–Ogden orthotropic strain-energy function for passive myocardium](holzapfel-ogden-orthotropic-myocardial-strain-energy.md)

## Sources

- J. M. Ball, "Convexity conditions and existence theorems in nonlinear elasticity", *Archive for Rational Mechanics and Analysis* 63 (1977), 337–403, Section 4, [doi:10.1007/BF00279992](https://doi.org/10.1007/BF00279992).
- G. A. Holzapfel and R. W. Ogden, "Constitutive modelling of passive myocardium: a structurally based framework for material characterization", *Philosophical Transactions of the Royal Society A* 367 (2009), 3445–3475, Section 4(c), [doi:10.1098/rsta.2009.0091](https://doi.org/10.1098/rsta.2009.0091).
- J. Schröder and P. Neff, "Invariant formulation of hyperelastic transverse isotropy based on polyconvex free energy functions", *International Journal of Solids and Structures* 40 (2003), 401–445, Section 3, [doi:10.1016/S0020-7683(02)00458-4](https://doi.org/10.1016/S0020-7683(02)00458-4).
