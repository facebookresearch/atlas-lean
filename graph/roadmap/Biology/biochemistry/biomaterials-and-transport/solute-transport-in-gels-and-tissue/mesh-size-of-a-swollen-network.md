# Mesh size of a swollen network

In the Peppas group's model the mesh size $\xi$ of a swollen network is the distance between junctions, which their formula gives as a root-mean-square length: the unperturbed end-to-end length of a network chain, reduced by the phantom factor $(1 - 2/f)^{1/2}$ and multiplied by the swelling factor $\phi_s^{-1/3}$.

For a network with junction functionality $f > 2$, degree of polymerization $N_j$ between junctions, $\lambda$ backbone bonds of mean length $\bar l$ per repeat unit and Flory characteristic ratio $C_\infty$, swollen to polymer volume fraction $\phi_s \in (0,1)$, Richbourg, Ravikumar and Peppas define

$$\xi = \phi_s^{-1/3}\left[\left(1 - \frac{2}{f}\right)\bar l^{2} C_\infty \lambda N_j\right]^{1/2} .$$

A different, mechanical length is obtained from the shear modulus $G$ of the swollen gel via classical rubber elasticity (Li and Mooney, Box 1):

$$r_{mesh} = \left(\frac{6RT}{\pi N_{Av} G}\right)^{1/3}.$$

## Context

Graduate. Typical hydrogel mesh sizes are 5–100 nm (Li and Mooney), to be compared like with like: hydrodynamic diameters of 4.1 nm for lysozyme and 10.7 nm for IgG against diameter-like lengths, radii against radii. For PEG the Hydrogel Design values are $\bar l = 0.15$ nm, $C_\infty = 4$, $\lambda = 3$. Canal and Peppas (1989) introduced a regime-dependent correlation between mesh size and equilibrium polymer fraction; the factor $1 - 2/f$ is the later phantom-network correction. If a relaxed (formation) state at fraction $\phi_r$ is used as reference, lengths scale by $(\phi_r/\phi_s)^{1/3}$ instead of $\phi_s^{-1/3}$. Real networks have a distribution of mesh sizes, which a scalar $\xi$ does not describe. Li and Mooney do not state a geometric reading of $r_{mesh}$; if $G = \nu k_BT$, the formula is the diameter of a sphere containing one elastic strand (Expansion), a different length from the portal radius on the [mesh radius](mesh-radius-of-regular-lattice-networks.md) page.

## Depends on

- [Free-swelling equilibrium of a neutral gel (Flory–Rehner)](../network-formation-and-swelling/free-swelling-equilibrium-of-a-neutral-gel.md)
- [Shear modulus of a swollen network](../network-formation-and-swelling/shear-modulus-of-a-swollen-network.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Real power with a negated exponent](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-neg.md)
- [Natural power of a real root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow-inv-nat-cast-pow.md)

## Expansion

- The mean-square end-to-end distance $C_\infty n\bar l^2$ of a chain with $n=\lambda N_j$ bonds.
- The phantom correction factor $1-2/f$ for that mean square.
- Affine scaling of lengths from the dry and relaxed reference states.
- The volume relation $\pi r_{mesh}^3/6=k_BT/G$ for one elastic chain per sphere of diameter $r_{mesh}$ under $G=\nu k_BT$, with $\nu$ the number of elastic chains per unit volume and $k_B$ Boltzmann's constant.
- The diameter and radius conventions for the mechanical length, with respective factors $6/\pi$ and $3/(4\pi)$ inside the cube root.
- Conditions for agreement of $\xi$ and $r_{mesh}$.

## Sources

- N. R. Richbourg, A. Ravikumar and N. A. Peppas, "Solute Transport Dependence on 3D Geometry of Hydrogel Networks", Macromolecular Chemistry and Physics (2021), <https://doi.org/10.1002/macp.202100138>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8389770/>: Eq. (2) and the definitions following it
- Hydrogel Design, "Mesh Transport" (model pages, accessed November 2026), <https://hydrogeldesign.org/the-model/mesh-transport/>: the mesh size equation and the parameter notes (PEG and PVA values, typical ranges)
- T. Canal and N. A. Peppas, "Correlation between mesh size and equilibrium degree of swelling of polymeric networks", Journal of Biomedical Materials Research 23, 1183–1193 (1989), <https://doi.org/10.1002/jbm.820231007>; only the abstract was read, at <https://pubmed.ncbi.nlm.nih.gov/2808463/>: abstract: the correlation between mesh size and equilibrium polymer volume fraction and the change of exponent with water content
- J. Li and D. J. Mooney, "Designing hydrogels for controlled drug delivery", Nature Reviews Materials 1, 16071 (2016), <https://doi.org/10.1038/natrevmats.2016.71>; author manuscript read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC5898614/>: Box 1 (modulus-based mesh length) and the section "Mesh size controls diffusion and release" (typical mesh sizes and protein sizes)
