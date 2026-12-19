# Hyper-Raman Selection Rules

A fundamental of symmetry $\Gamma$ is hyper-Raman allowed exactly when $\Gamma$ occurs in the representation of the first hyperpolarizability, a third-rank tensor symmetric in its incident indices; hence every infrared-active mode is hyper-Raman active, and in centrosymmetric molecules only $u$ modes are.

Let $G$ be a finite point group acting on $\mathbb{R}^3$ by the vector representation $\Gamma_V$ with real character $\chi_V$. In the nonresonant electric-dipole, harmonic, double-harmonic approximation, the hyper-Raman intensity of the fundamental of a normal coordinate $Q$ spanning an irreducible representation $\Gamma$ is governed by the derived hyperpolarizability $\partial\beta_{ijk}/\partial Q$, where $\beta_{ijk}=\beta_{ikj}$ (two identical incident photons). The components $\beta_{ijk}$ span $\Gamma_\beta=\Gamma_V\otimes\mathrm{Sym}^2\Gamma_V$, with character

$$
\chi_\beta(g)=\chi_V(g)\,\frac{\chi_V(g)^2+\chi_V(g^2)}{2} .
$$

Theorem. Symmetry permits a nonzero $G$-equivariant derived tensor $\partial\beta/\partial Q$ if and only if the multiplicity $n_\Gamma=|G|^{-1}\sum_{g}\overline{\chi_\Gamma(g)}\chi_\beta(g)$ is positive; if $n_\Gamma=0$ the derived tensor vanishes identically. Moreover: (i) every $\Gamma\subset\Gamma_V$ (infrared active) has $n_\Gamma>0$, since $\mathrm{Sym}^2\Gamma_V$ contains the trivial representation (the invariant $\delta_{jk}$); (ii) if $G$ contains the inversion $i$, then $\chi_\beta(i)=-\chi_\beta(e)$, so $n_\Gamma>0$ forces $\Gamma$ to be odd ($u$) under $i$; (iii) modes silent in both infrared and Raman can be active, e.g. in $O_h$, $\Gamma_\beta=T_{1u}\otimes(A_{1g}\oplus E_g\oplus T_{2g})$ contains $T_{2u}$, so the $t_{2u}$ bending mode of $\mathrm{SF_6}$ is hyper-Raman active.

## Context

Hyper-Raman spectroscopy reaches vibrations invisible to both infrared absorption and ordinary Raman scattering, completing the vibrational assignment of highly symmetric molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

The derived tensor at equilibrium is a $G$-intertwiner from the space of $Q$ (carrying $\Gamma$) to the tensor space (carrying $\Gamma_\beta$), so Schur's lemma gives nonzero intertwiners exactly when $\Gamma\subset\Gamma_\beta$. The character of the symmetric square is the standard formula $(\chi(g)^2+\chi(g^2))/2$. Item (i) uses $\Gamma_V\otimes\mathbf{1}=\Gamma_V$; item (ii) uses $\chi_V(i)=-3$ and $i^2=e$. Item (iii) is a direct character computation in $O_h$ using $T_{1u}\otimes E_g=T_{1u}\oplus T_{2u}$. Prerequisites are character theory of finite groups, symmetric powers of representations, and the perturbative expression of hyper-Raman scattering in terms of $\beta$.

## Sources

- S. J. Cyvin, J. E. Rauch, J. C. Decius, Theory of Hyper-Raman Effects (Nonlinear Inelastic Light Scattering): Selection Rules and Depolarization Ratios for the Second-Order Polarizability, J. Chem. Phys. 43, 4083-4095 (1965), [doi:10.1063/1.1696646](https://doi.org/10.1063/1.1696646)
