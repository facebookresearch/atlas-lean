# Scott correction theorem for heavy atoms and molecules

The ground state energy of a heavy neutral atom or molecule equals its Thomas–Fermi energy plus the Scott correction $\frac q4\sum_kZ_k^2$ in Hartree units, up to $o(Z^2)$; for real electrons ($q=2$) the correction is $\frac12\sum_kZ_k^2$.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$, so electrons have kinetic energy $-\frac12\Delta$, and $q\ge1$ spin states. Let $E^{\mathrm Q}_N(Z_k,R_k)$ be the infimum of the spectrum of the clamped-nuclei Hamiltonian of $N$ electrons with nuclear repulsion on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^N)$, and let $E^{\mathrm{TF}}$ be the Thomas–Fermi energy with constant $\gamma_q=\frac3{10}(6\pi^2/q)^{2/3}$ and nuclear repulsion, as in the Lieb–Simon asymptotic exactness theorem. The Hamiltonian generalizes the linked clamped-nuclei electronic Hamiltonian, stated there for integer charges and two spin states, to the real charges $z_kZ$ and $q$ spin states, with the nuclear repulsion added as that page allows.

Theorem. Fix $K\ge1$, $z_1,\dots,z_K > 0$ with $\sum_kz_k=1$ and distinct $r_1,\dots,r_K\in\mathbb R^3$. For integers $Z\ge1$ put $Z_k=z_kZ$, $R_k=Z^{-1/3}r_k$ and $N=Z$ (neutrality). Thus $|R_k-R_l|\ge cZ^{-1/3}$ for $k\ne l$ with $c=\min_{k\ne l}|r_k-r_l| > 0$ if $K\ge2$: the nuclei are separated on the Thomas–Fermi length scale. For $K=1$ this condition is empty, and one can take $c=1$. Then, as $Z\to\infty$,

$$E^{\mathrm Q}_Z(z_kZ,Z^{-1/3}r_k)=Z^{7/3}E^{\mathrm{TF}}(1;z_k,r_k)+\frac q4\sum_{k=1}^K(z_kZ)^2+o(Z^2).$$

For a neutral atom ($K=1$) this is $E^{\mathrm Q}(Z)=-c_{\mathrm{TF}}Z^{7/3}+\frac q4Z^2+o(Z^2)$, which for $q=2$ reads $-c_{\mathrm{TF}}Z^{7/3}+\frac12Z^2+o(Z^2)$.

## Context

Graduate/research. Scott predicted the correction from the innermost electrons, at distance of order $Z^{-1}$ from each nucleus, where the semiclassical approximation fails and the electrons behave like a hydrogenic (Bohr) atom. The constant depends on the kinetic coefficient: with kinetic energy $-\Delta$ the correction is $\frac q8\sum_kZ_k^2$, that is $\frac14\sum_kZ_k^2$ for $q=2$. For atoms, Siedentop and Weikard proved the upper bound (abstract of their 1987 paper), and Hughes and Siedentop and Weikard proved lower bounds agreeing with the Scott correction (titles of their papers); Fefferman and Seco credit the rigorous proof of the atomic Scott conjecture to Hughes and Siedentop–Weikard (their Eq. (4)). The molecular case is due to Ivrii and Sigal. Fefferman and Seco's [three-term expansion](fefferman-seco-atomic-energy-expansion.md) contains the atomic Scott term, as $\frac q8Z^2$ in the normalization with kinetic energy $-\Delta$.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory](lieb-simon-asymptotic-exactness-of-thomas-fermi.md)

## Proof depends on

- [Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory](lieb-simon-asymptotic-exactness-of-thomas-fermi.md)
- [Lieb–Oxford inequality](../density-functional-theory/lieb-oxford-inequality.md)
- [Hydrogen-like energy levels](../angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-energy.md)
- [Hydrogen-like levels hold 2n² states with spin](../angular-momentum-rigid-rotor-and-hydrogen-like-a/hydrogen-degeneracy-spin.md)

## Expansion

Reduce to a one-body problem as in the Thomas–Fermi lower bound: by the Lieb–Oxford inequality the repulsion is at least $D(\rho_\Psi,\rho_\Psi)-C\int\rho_\Psi^{4/3}=D(\rho_\Psi,\rho_\Psi)-O(Z^{5/3})$, so it suffices to show that the sum of negative eigenvalues of $-\frac12\Delta-\phi_{\mathrm{TF}}$ (with $q$ spin states) equals its semiclassical value plus $\frac q4\sum_kZ_k^2+o(Z^2)$, together with a matching trial state. Near each nucleus $\phi_{\mathrm{TF}}(x)=Z_k/|x-R_k|+O(Z^{4/3})$, and the hydrogenic computation gives the correction: for $-\frac12\Delta-Z/|x|$ with eigenvalues $-Z^2/(2n^2)$ of degeneracy $qn^2$, filling shells $n\le L$ gives $N=q(\frac{L^3}3+\frac{L^2}2+\frac L6)$ and energy $-\frac q2Z^2L=-\frac{Z^2}2(3q^2N)^{1/3}+\frac q4Z^2+o(Z^2)$, while the semiclassical value is the first term. Away from the nuclei, multiscale semiclassical analysis gives errors $o(Z^2)$. Missing prerequisites: semiclassical sums of eigenvalues with $o(h^{-2})$ errors near Coulomb singularities, and localization of the one-body problem near each nucleus.

## Sources

- Heinz Siedentop and Rudi Weikard, *On the leading energy correction for the statistical model of the atom: Interacting case*, Communications in Mathematical Physics 112 (1987), no. 3, 471–490; the abstract states the upper bound. <https://doi.org/10.1007/bf01218487>
- Heinz Siedentop and Rudi Weikard, *On the leading correction of the Thomas-Fermi model: Lower bound*, Inventiones Mathematicae 97 (1989), no. 1, 159–193. <https://doi.org/10.1007/bf01850659>
- Webster Hughes, *An atomic energy lower bound that agrees with Scott's correction*, Advances in Mathematics 79 (1990), no. 2, 213–270. <https://doi.org/10.1016/0001-8708(90)90063-s>
- V. Ja Ivrii and I. M. Sigal, *Asymptotics of the Ground State Energies of Large Coulomb Systems*, The Annals of Mathematics 138 (1993), no. 2, 243–335. <https://doi.org/10.2307/2946613>
- Charles L. Fefferman and Luis A. Seco, *On the Dirac and Schwinger corrections to the ground-state energy of an atom*, Advances in Mathematics 107 (1994), no. 1, 1–185, Introduction, Eq. (4), and the Main Theorem of the section "Computation of the Ground-State Energy"; numbers from the authors' version hosted by L. A. Seco, <https://seco.risklab.ca/wp-content/uploads/2023/01/Dirac-Schwinger-correction.pdf>. <https://doi.org/10.1006/aima.1994.1060>
