# WLC–POW red-cell membrane energy

This page defines the potential energy of the multiscale red-cell membrane model of Fedosov, Caswell and Karniadakis: a
triangulated network of springs with bending, area and volume penalties. The membrane is a set of vertices $x_1, \dots, x_{N_v} \in \mathbb{R}^3$
forming a closed two-dimensional triangulated network with $N_s$ edges (springs) and $N_t$ triangles; this page takes it to
be a nondegenerate, closed, embedded triangulated surface, so that the triangle areas, the enclosed volume and the
angles between adjacent triangles are defined (a page restriction). Its potential
energy is

$$V(\{x_i\}) = V_{\mathrm{in\text{-}plane}} + V_{\mathrm{bending}} + V_{\mathrm{area}} + V_{\mathrm{volume}}.$$

Each spring $j$ of length $l_j$ carries an attractive worm-like-chain (WLC) energy and a repulsive power-law (POW)
energy,

$$V_{\mathrm{in\text{-}plane}} = \sum_{j = 1}^{N_s} \left[ \frac{k_B T\, l_m \left( 3 x_j^2 - 2 x_j^3 \right)}{4 p\, (1 - x_j)} + \frac{k_p}{(n - 1)\, l_j^{\,n - 1}} \right], \qquad x_j = \frac{l_j}{l_m} \in (0, 1),$$

where $l_m > 0$ is the maximum spring extension, $p > 0$ the persistence length, $k_B T > 0$ the energy unit, $k_p > 0$
the POW constant and $n > 0$, $n \ne 1$, the power (the restriction $n \ne 1$ is a page restriction: the printed POW
formula is undefined at $n = 1$); the equilibrium length $l_0$ of a
spring is where the two forces balance. The bending energy is

$$V_{\mathrm{bending}} = \sum_{j = 1}^{N_s} k_b \left[ 1 - \cos(\theta_j - \theta_0) \right],$$

where $\theta_j$ is the angle between the outward normals of the two triangles sharing edge $j$ (so $\theta_j = 0$ when the two
triangles are coplanar), $\theta_0$ the spontaneous angle and $k_b$ the bending constant. With $A$ and $V$ the total area and enclosed volume, $A_j$ the area of triangle $j$, and targets
$A_0^{\mathrm{tot}}$, $V_0^{\mathrm{tot}}$ and $A_0$,

$$V_{\mathrm{area}} = \frac{k_a (A - A_0^{\mathrm{tot}})^2}{2 A_0^{\mathrm{tot}}} + \sum_{j = 1}^{N_t} \frac{k_d (A_j - A_0)^2}{2 A_0}, \qquad V_{\mathrm{volume}} = \frac{k_v (V - V_0^{\mathrm{tot}})^2}{2 V_0^{\mathrm{tot}}},$$

with global-area, local-area and volume coefficients $k_a$, $k_d$, $k_v$. This page takes $A_0^{\mathrm{tot}}$, $A_0$ and
$V_0^{\mathrm{tot}}$ positive and $k_a$, $k_d$, $k_v$ and $k_b$ nonnegative (page restrictions).

In the **stress-free** version of the model, each spring $i$ has its own reference length $l_0^i > 0$, equal to its length
in the initial triangulation, its own maximum extension $l_m^i = l_0^i x_0$ for a common factor $x_0 > 1$,
and its own given constants $p^i > 0$ and $k_p^i > 0$; spring $i$ enters $V_{\mathrm{in\text{-}plane}}$ with $l_m^i$, $p^i$
and $k_p^i$ in place of $l_m$, $p$ and $k_p$.

## Remarks

The source's claims beyond the statement above. The source defines $\theta_j$ as "the instantaneous angle between two adjacent triangles having the common edge j" (Model framework, Red blood cell model, after Eq. 3).

Background from the source, not part of the definition.

The source takes $x_0 = 2.2$.

The source computes these constants "individually for each spring based on
Eq. 6 and a given $\mu_0$", and asserts that each spring is then at equilibrium at $l_0^i$. This page does not state
that procedure or that equilibrium: Eq. (6) is written with $x_0 = l_0 / l_m < 1$, while the stress-free
paragraph uses $l_m^i = l_0^i \times x_0$ with $x_0 = 2.2$, and the source does not state how the two senses of $x_0$
are related. The source adds membrane viscosity through dissipative and random forces on each spring (its
equations (8)–(9)); they are not part of this page, because the dissipative force is printed with
$(v_{ij} \times e_{ij})\, e_{ij}$, which is not a well-formed vector expression.

The source also gives linear shear, area-compression and Young's moduli of a regular hexagonal network with these
energies, and relates $k_b$ to a Helfrich bending rigidity; those relations come from a linear analysis and are not part
of this definition.

## Sources

- D. A. Fedosov, B. Caswell and G. E. Karniadakis, "A multiscale red blood cell model with accurate mechanics,
  rheology, and dynamics", *Biophysical Journal* 98(10) (2010), 2215–2225, <https://doi.org/10.1016/j.bpj.2010.02.002>:
  published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC2872218/>), section Model framework, Red
  blood cell model, equations (1)–(6), the stress-free model paragraph and section Membrane viscoelasticity, equations
  (8)–(9).
