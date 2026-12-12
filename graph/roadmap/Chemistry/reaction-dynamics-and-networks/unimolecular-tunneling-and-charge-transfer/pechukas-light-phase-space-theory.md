# Pechukas–Light Phase-Space Theory Rate

Phase-space theory gives the rate of a barrierless dissociation at fixed energy $E$ and angular momentum $J$ as $k(E,J)=N_{\mathrm{PST}}(E,J)/(h\rho(E,J))$, counting fragment states allowed by energy and angular-momentum conservation and the centrifugal barrier.

Let a molecule with total angular momentum quantum number $J\in\tfrac12\mathbb{Z}_{\ge 0}$ dissociate into two fragments of reduced mass $\mu>0$ interacting at long range through the isotropic potential $V(r)=-C_n r^{-n}$ with $C_n>0$ and $n>2$. Energies are measured from the separated-fragment ground state. Index the internal states of the fragment pair by $\alpha$, with energy $\varepsilon_\alpha\ge 0$ and coupled rotational quantum number $j_\alpha$. For orbital quantum number $l\in\mathbb{Z}_{\ge 0}$ put $L_l=\hbar^2l(l+1)/(2\mu)$; the effective potential $V(r)+L_l r^{-2}$ has, for $l\ge 1$, the maximum

$$
B(l)=\frac{n-2}{n}\,L_l^{\,n/(n-2)}\left(\frac{2}{nC_n}\right)^{2/(n-2)},
$$

and $B(0)=0$. Define the phase-space-theory count at fixed projection quantum number

$$
N_{\mathrm{PST}}(E,J)=\#\{(\alpha,l):\ |j_\alpha-l|\le J\le j_\alpha+l,\ \varepsilon_\alpha+B(l)\le E\},
$$

assumed finite, and let $\rho(E,J)>0$ be the density of reactant states of angular momentum $J$ at energy $E$, where $h=2\pi\hbar$.

**Statement.** Assume that at fixed $(E,J)$ all states of the strongly coupled complex are equally probable, that the bottleneck to dissociation is the orbiting (centrifugal-barrier) dividing surface of the isotropic potential, and that every fragment state crossing it outward does not return. Then the specific rate is

$$
k_{\mathrm{PST}}(E,J)=\frac{N_{\mathrm{PST}}(E,J)}{h\,\rho(E,J)} .
$$

Moreover $N_{\mathrm{PST}}(E,J)$ is nondecreasing in $E$, and, because the orbiting surface is one admissible dividing surface, $k_{\mathrm{PST}}(E,J)$ is bounded below by the variational (minimum-count) statistical rate $\min_S N_S(E,J)/(h\rho(E,J))$ taken over admissible dividing surfaces $S$ that include it.

## Context

Phase-space theory is the statistical theory for loose, barrierless transition states such as simple bond fissions and ion–molecule associations, and it enforces detailed balance between association and dissociation. It is the loose-transition-state limit of the statistical adiabatic channel model.

## Depends on

- [Rice–Ramsperger–Kassel–Marcus Microcanonical Rate Formula](rrkm-microcanonical-unimolecular-rate.md)

## Proof depends on

- [Rice–Ramsperger–Kassel–Marcus Microcanonical Rate Formula](rrkm-microcanonical-unimolecular-rate.md)

## Expansion

The formula is the microcanonical flux-over-population identity of RRKM theory applied at fixed $(E,J)$ to the orbiting dividing surface, where the count of open states is the number of fragment states that can surmount the centrifugal barrier. The barrier height follows by solving $d/dr\,[V(r)+L_lr^{-2}]=0$, giving $r_*^{\,n-2}=nC_n/(2L_l)$, and substituting. Angular-momentum coupling contributes the triangle condition, since coupling $j_\alpha$ and $l$ yields exactly one state of total $J$ at fixed projection whenever the triangle inequality holds. Prerequisites include the quantum angular-momentum addition rule, the fixed-$J$ microcanonical flux theorem, and the variational principle that every dividing-surface flux bounds the exact no-recrossing rate from above.

## Sources

- [P. Pechukas and J. C. Light, On detailed balancing and statistical theories of chemical kinetics, J. Chem. Phys. 42 (1965) 3281–3291](https://doi.org/10.1063/1.1696411)
