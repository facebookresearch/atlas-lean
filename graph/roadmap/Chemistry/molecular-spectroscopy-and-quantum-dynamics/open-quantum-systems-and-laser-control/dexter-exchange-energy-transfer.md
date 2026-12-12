# Dexter Exchange Energy-Transfer Rate Theorem

Under the golden rule, the Condon approximation and an exponentially decaying exchange integral, the electronic energy-transfer rate equals $(2\pi/\hbar)K^2e^{-2R/L}J$, with $J$ the overlap of independently normalized donor-emission and acceptor-absorption profiles; spin-conserving exchange also allows triplet-triplet transfer.

Let a donor-acceptor pair at separation $R>0$ have initial electronic state $|D^{*}A\rangle$ and final state $|DA^{*}\rangle$, nuclear Hamiltonians for donor and acceptor that act on independent coordinates, and initial nuclear states in thermal equilibrium. Assume:

1. (Golden rule) the transfer rate is $k=\frac{2\pi}{\hbar}\sum_{i,f}p_i|\langle f|V|i\rangle|^2\delta(E_f-E_i)$, where $p_i$ are the initial Boltzmann weights and $V$ is the intermolecular electronic interaction;
2. (Condon factorization) $\langle f|V|i\rangle=U(R)\langle\chi_f|\chi_i\rangle$ with an electronic matrix element $U(R)$ independent of nuclear coordinates;
3. (Exchange decay) $|U(R)|^2=K^2e^{-2R/L}$ for constants $K>0$ and $L>0$.

Define the donor emission profile $F_D(E)=\sum_{v,v'}p^{D}_v|\langle\chi^{D}_{v'}|\chi^{D^{*}}_v\rangle|^2\delta\big(E-(E^{D^{*}}_v-E^{D}_{v'})\big)$ and the acceptor absorption profile $F_A(E)=\sum_{w,w'}p^{A}_w|\langle\chi^{A^{*}}_{w'}|\chi^{A}_w\rangle|^2\delta\big(E-(E^{A^{*}}_{w'}-E^{A}_w)\big)$, and assume they are (after homogeneous broadening) probability densities on $\mathbb R$.

**Theorem.** $\int F_D(E)\,dE=\int F_A(E)\,dE=1$, so the spectral overlap $J=\int_{\mathbb R}F_D(E)F_A(E)\,dE$ is independent of the donor and acceptor oscillator strengths, and

$$
k=\frac{2\pi}{\hbar}K^2e^{-2R/L}J .
$$

Moreover, if $V$ is spin independent then $U(R)=0$ unless the initial and final electronic states have the same total spin $S$ and projection $M_S$; in particular the transfer ${}^{3}D^{*}+{}^{1}A\to{}^{1}D+{}^{3}A$ is allowed by exchange even though both local transitions are spin forbidden.

## Context

Dexter's formula is the standard theory of short-range sensitization, triplet-triplet energy transfer and triplet quenching in photochemistry and organic optoelectronics, complementing long-range dipolar transfer with an exponential distance law.

## Depends on

None.

## Proof depends on

None.

## Expansion

Insert the Condon factorization into the golden rule, use independence of the donor and acceptor nuclear coordinates to factor each Franck-Condon overlap as a product, and write $\delta(E_f-E_i)=\int\delta(E-\Delta E_D)\delta(E-\Delta E_A)\,dE$ to obtain the convolution $J$. Normalization of $F_D$ and $F_A$ is completeness of the vibrational eigenbases, $\sum_{v'}|\langle\chi_{v'}|\chi_v\rangle|^2=1$, together with $\sum_vp_v=1$, which is why no oscillator strength appears. The spin selection rule follows because a spin-independent $V$ commutes with the total spin operators, so its matrix elements between different $(S,M_S)$ sectors vanish. Prerequisites are the golden-rule rate as a distributional limit, rigorous treatment of the delta functions by broadening, completeness of harmonic or anharmonic vibrational bases, and the representation theory of total spin for two-center states.

## Sources

- [D. L. Dexter, A Theory of Sensitized Luminescence in Solids, J. Chem. Phys. 21, 836-850 (1953)](https://doi.org/10.1063/1.1699044)
