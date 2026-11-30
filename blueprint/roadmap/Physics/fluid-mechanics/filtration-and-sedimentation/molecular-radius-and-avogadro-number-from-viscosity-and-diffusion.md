# Molecular radius and Avogadro's number from viscosity and diffusion

If dissolved molecules act as rigid spheres, the viscosity increment of a dilute solution fixes $N_Aa^3$ and the Stokes–Einstein diffusion coefficient fixes $N_Aa$. Together they determine the molecular radius $a$ and Avogadro's number $N_A$ uniquely.

Let $R,T,\eta,D,M,c,\kappa>0$: the gas constant, the temperature, the solvent viscosity, the measured diffusion coefficient of the solute, its molar mass, its mass per unit volume of solution, and the measured relative viscosity increment $\kappa=\eta^*/\eta-1$ of the solution. Assume the model hypotheses

1. the solute molecules are rigid spheres of radius $a$ whose suspension obeys the dilute law $\eta^*=\eta\,(1+\tfrac52\phi)$, where $\phi=\dfrac{cN_A}{M}\cdot\dfrac{4\pi a^3}{3}$ is their volume fraction;
2. their diffusion coefficient obeys the Stokes–Einstein relation $D=\dfrac{RT}{6\pi\eta aN_A}$.

Then exactly one pair $(a,N_A)\in(0,\infty)^2$ satisfies both, namely, with $q=\dfrac{RT}{6\pi\eta D}$,

$$a=\sqrt{\frac{3M\kappa}{10\pi c\,q}},\qquad N_A=\frac qa .$$

More generally, if the coefficient $\tfrac52$ in hypothesis 1 is replaced by any $\beta>0$, the solution is $a=\sqrt{3M\kappa/(4\pi\beta c q)}$ and $N_A=q/a$, so on the same data the inferred $N_A$ is proportional to $\sqrt\beta$. For example, changing $\beta$ from $1$ to $\tfrac52$ on the same data multiplies the inferred $N_A$ by $\sqrt{5/2}$.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Effective viscosity of a dilute suspension of rigid spheres](effective-viscosity-of-a-dilute-suspension-of-spheres.md), the source of hypothesis 1.
- [Stokes–Einstein diffusivity of a sphere](../../../Biology/biochemistry/biomaterials-and-transport/solute-transport-in-gels-and-tissue/stokes-einstein-diffusivity-of-a-sphere.md), the source of hypothesis 2.

## Expansion

Hypothesis 2 is equivalent to $N_Aa=q$. Hypothesis 1 reads $\kappa=\beta\cdot\tfrac{4\pi}{3}\cdot\tfrac{c}{M}\,N_Aa^3=\tfrac{4\pi\beta c}{3M}\,q\,a^2$. Since $q,c,\beta>0$ this has the unique positive root $a$ above, and $N_A=q/a>0$ is then forced; conversely these values satisfy both equations. The Stokes–Einstein relation itself comes from balancing diffusion against the Stokes drag $6\pi\eta a v$ on a sphere. The model treats the hydrodynamic radius (molecule plus bound solvent) as the radius, and the dilute law requires $\phi\ll1$; Einstein applied the method to sugar dissolved in water, and his 1911 note corrects a calculation error in the 1906 estimate; Duerinckx and Gloria recount this (Section 1.1).

## Sources

- A. Einstein, Eine neue Bestimmung der Moleküldimensionen, *Annalen der Physik* 324 (1906) 289–306, [doi:10.1002/andp.19063240204](https://doi.org/10.1002/andp.19063240204).
- A. Einstein, Berichtigung zu meiner Arbeit: „Eine neue Bestimmung der Moleküldimensionen“, *Annalen der Physik* 339 (1911) 591–592, [doi:10.1002/andp.19113390313](https://doi.org/10.1002/andp.19113390313).
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); open version [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3), Section 1.1.
