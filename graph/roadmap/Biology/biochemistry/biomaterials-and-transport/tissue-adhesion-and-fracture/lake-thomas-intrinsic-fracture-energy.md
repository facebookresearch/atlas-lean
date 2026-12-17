# Lake–Thomas intrinsic fracture energy of a gel

In the Lake–Thomas model the intrinsic fracture energy is the work to rupture the strands crossing unit area of the crack plane, $\Gamma_0 = U_f m$; for a fixed network topology, isotropic swelling dilutes the crossing strands as $C^{2/3}$.

Let $U_f$ be the modelled work required to rupture one network strand bridging the crack plane and $m$ the number of strands crossing unit area of the undeformed gel. The Lake–Thomas intrinsic fracture energy is

$$\Gamma_0 = U_f\,m, \qquad m = m_{dry}\,C^{2/3},$$

where, for a gel obtained by isotropic swelling of a given dry network, $m_{dry}$ is the areal strand density of that dry network and $C$ the polymer volume fraction of the gel. With $U_f m_{dry} \approx 50$ J/m² for common elastomers, a gel with about 90% water gives the source's estimate of about 10 J/m²; Zhao notes that Eq. (4) tends to overestimate dilute, loosely crosslinked gels.

## Context

Graduate. The estimate explains the brittleness of single-network gels and motivates adding dissipation, as in double-network and alginate–polyacrylamide gels and tough tissue adhesives. $U_f$ is the elastic work stored in a strand at rupture, not the chemical bond dissociation energy: Wang et al. (2019) estimate the stored energy per bond at fracture at about 60 kJ/mol for typical hydrocarbon polymers, well below typical C–C dissociation energies. Trends with strand length are not unconditional: changing crosslink density changes both $U_f$ and $m$.

## Depends on

- [Fracture energy of a hydrogel: intrinsic and dissipative parts](fracture-energy-of-a-hydrogel.md)

## Proof depends on

None.

## Expansion

Needed: the Lake–Thomas expression of $U_f$ as the number of segments per strand times a per-segment rupture work (with the assumption that all segments of a bridging strand are loaded near rupture), its molecular adjustment (Wang et al.), the dependence of $m$ on strand length and polymer density for a stated topology (for monodisperse Gaussian strands at fixed polymer density $m$ decreases with strand length), and the geometric argument for $C^{2/3}$ under isotropic swelling of a fixed topology.

- Prove the following for reversible, purely enthalpic stretching from zero force. Let $L_0=Nl$ be the unloaded contour length of a strand of $N\ge1$ identical repeat units, each of relaxed length $l$. If $L=L_0(1+f/f_s)$ with a fixed force scale $f_s>0$ up to the breaking force $f_{break}$, then the enthalpic energy stored per unit at rupture is $f_{break}^2\,l/(2f_s)$ (stated without proof in Wang et al., 2019, Eq. (3)).

## Sources

- X. Zhao, "Multi-scale multi-mechanism design of tough hydrogels: building dissipation into stretchy networks", Soft Matter 10, 672–687 (2014), <https://doi.org/10.1039/C3SM52272E>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4040255/>: Section 2.2, Eqs. (3)–(4), Figure 3a and the following estimate
- S. Wang, S. Panyukov, M. Rubinstein and S. L. Craig, "Quantitative Adjustment to the Molecular Energy Parameter in the Lake–Thomas Theory of Polymer Fracture Energy", Macromolecules 52, 2772–2777 (2019); open copy read at <https://par.nsf.gov/servlets/purl/10111948>: abstract: stored energy per bond at fracture of about 60 kJ/mol, well below typical C–C bond dissociation energy
