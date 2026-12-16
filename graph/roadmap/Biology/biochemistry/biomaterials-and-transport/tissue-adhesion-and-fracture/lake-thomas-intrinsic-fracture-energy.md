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

- Prove that for a network with $\nu$ elastically active strands per unit volume and mean undeformed end-to-end distance $R_0$, the number of strands crossing unit area of a plane is $\nu R_0/2$ (used without proof in Wang et al., 2019, Eq. (1), citing G. J. Lake and A. G. Thomas, *The strength of highly elastic materials*, 1967).
- Prove that for monodisperse Gaussian strands of $N$ repeat units at fixed polymer density, $\nu R_0/2$ decreases as $N$ grows (not covered in Zhao, 2014, Section 2.2).
- Prove that in the Lake–Thomas model the work to rupture one bridging strand is $U_f = nU$, with $n$ the number of repeat units along the strand and $U$ the energy stored in each repeat unit when the strand ruptures, every repeat unit of a bridging strand being loaded near rupture when it breaks (used without proof in Wang et al., 2019, Eq. (1), citing G. J. Lake and A. G. Thomas, *The strength of highly elastic materials*, 1967).
- Prove that if the contour length of a strand grows with tension $f$ as $L = L_0(1 + f/f_s)$, the enthalpic energy stored per repeat unit of length $l$ at the breaking force $f_{break}$ is $f_{break}^2\,l/(2f_s)$ (stated without proof in Wang et al., 2019, Eq. (3)).
- Prove that isotropic swelling of a fixed dry network to polymer volume fraction $C$ keeps the number of strands crossing each material surface and multiplies the area of that surface by $C^{-2/3}$ (used without proof in Zhao, 2014, Section 2.2, Eq. (4)).

## Sources

- X. Zhao, "Multi-scale multi-mechanism design of tough hydrogels: building dissipation into stretchy networks", Soft Matter 10, 672–687 (2014), <https://doi.org/10.1039/C3SM52272E>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4040255/>: Section 2.2, Eqs. (3)–(4), Figure 3a and the following estimate
- S. Wang, S. Panyukov, M. Rubinstein and S. L. Craig, "Quantitative Adjustment to the Molecular Energy Parameter in the Lake–Thomas Theory of Polymer Fracture Energy", Macromolecules 52, 2772–2777 (2019); open copy read at <https://par.nsf.gov/servlets/purl/10111948>: abstract: stored energy per bond at fracture of about 60 kJ/mol, well below typical C–C bond dissociation energy
