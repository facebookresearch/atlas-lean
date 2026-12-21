# Radial diffusion in a sphere with a perfect sink

Fix a sphere of radius $R>0$, a constant diffusivity $D>0$ and a uniform initial concentration $c_i>0$ of dissolved drug. A perfect sink holds the concentration at the surface at zero for all positive times.

A **bounded radial solution** is a bounded, continuous function $c:[0,R]\times(0,\infty)\to\mathbb R$ of radius $r$ and time $t$. It is of class $C^2$ on $(0,R)\times(0,\infty)$ and satisfies

$$
\frac{\partial c}{\partial t}=\frac{D}{r^2}\frac{\partial}{\partial r}\left(r^2\frac{\partial c}{\partial r}\right)
\qquad (0<r<R,\ t>0).
$$

The boundary and initial conditions are

$$
c(R,t)=0\quad(t>0),\qquad \lim_{t\downarrow 0}c(r,t)=c_i\quad(0\le r<R).
$$

At the centre the concentration is continuous and finite; the differential equation is imposed only for $r>0$. No value or continuity is required at $(R,0)$.

Write $M_\infty$ for the initial drug mass and $M_t$ for the mass released by time $t$. Define

$$
M_\infty=\frac{4\pi R^3}{3}c_i,\qquad M_0=0,\qquad
M_t=M_\infty-4\pi\int_0^R r^2c(r,t)\,dr\quad(t>0).
$$

## Remarks

The source's claims beyond the statement above.

Mircioiu et al. (§2.6.2, discussion of Eq. (22)) report that the volume of the PLGA microspheres changed negligibly during the experiment they describe. The model treated the polymer as non-degrading over that period.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Mircioiu, V. Voicu, V. Anuta, A. Tudose, C. Celia, D. Paolino, M. Fresta, R. Sandulovici and I. Mircioiu, “Mathematical Modeling of Release Kinetics from Supramolecular Drug Delivery Systems”, *Pharmaceutics* 11(3), 140 (2019), <https://doi.org/10.3390/pharmaceutics11030140>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6471682/>: §2.5.1 after Eq. (17) for the sink condition, §2.6.1 Eq. (19) for radial diffusion, §2.6.1 Eq. (21) and §2.6.2 Eq. (22) for the release notation, and §2.6.3 for uniform loading and constant diffusivity in a sphere. The precise regularity, initial trace and mass integral are conventions of this definition.
