# Solovej's asymptotic neutrality theorem for Hartree–Fock atoms

In Hartree–Fock theory a nucleus of any charge $Z$ can bind at most $Z+C$ electrons for a universal constant $C$, and the ionization energy of Hartree–Fock atoms is bounded by a universal constant: heavy Hartree–Fock atoms are asymptotically neutral.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q=2$ spin states, and a single nucleus of charge $Z > 0$ at the origin. For $N\ge1$ let $\mathcal E^{\mathrm{HF}}_Z$ be the Hartree–Fock functional of the atom (as in the Lieb–Simon existence theorem, with $V(x)=Z/|x|$ and $U=0$) on orthonormal $N$-tuples in $H^1(\mathbb R^3;\mathbb C^2)$, and $E^{\mathrm{HF}}(N,Z)$ its infimum, with $E^{\mathrm{HF}}(0,Z)=0$. Say that $(N,Z)$ binds if the infimum $E^{\mathrm{HF}}(N,Z)$ is attained.

Theorem. There is a universal constant $C > 0$ such that for all $Z > 0$ and $N\ge1$:

1. if $(N,Z)$ binds, then $N\le Z+C$;
2. if $(N,Z)$ binds and $N\ge Z$, then the ionization energy satisfies $0\le E^{\mathrm{HF}}(N-1,Z)-E^{\mathrm{HF}}(N,Z)\le C$.

## Context

Research. This resolves the Hartree–Fock version of the ionization conjecture; the analogous statement for the full many-body Coulomb operator is the many-body ionization conjecture. By the Lieb–Simon existence theorem, $(N,Z)$ binds whenever $N < Z+1$, so the maximal number of bound Hartree–Fock electrons lies in $[Z, Z+C]$ up to rounding. Solovej also proved a universal bound on the radius of Hartree–Fock atoms. The bounds do not depend on the kinetic coefficient up to changing $C$.

## Depends on

- [Lieb–Simon existence theorem for Hartree–Fock ground states](lieb-simon-hartree-fock-existence-theorem.md)

## Proof depends on

- [Lieb–Simon existence theorem for Hartree–Fock ground states](lieb-simon-hartree-fock-existence-theorem.md)
- [Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory](lieb-simon-asymptotic-exactness-of-thomas-fermi.md)
- [Lieb's variational principle for Hartree–Fock theory](lieb-variational-principle-for-hartree-fock.md)

## Expansion

The key estimate compares the Hartree–Fock mean-field potential with the Thomas–Fermi potential at every distance from the nucleus: Solovej proves by induction over scales that the screened nuclear potential $\Phi_r$, the nuclear potential minus the potential of the electrons inside radius $r$, satisfies $|\Phi_r^{\mathrm{HF}}-\Phi_r^{\mathrm{TF}}|\le C r^{-4+\varepsilon}$ for $r$ in an intermediate range, using semiclassical estimates on each scale and the fact that the Thomas–Fermi potential is $\sim r^{-4}$ (Sommerfeld asymptotics). Outside a universal radius, the screened charge is then universally bounded, and multiplying the Hartree–Fock equation for the outermost orbitals by a suitable weight (as in Lieb's excess-charge argument) bounds the excess charge and the ionization energy. Missing prerequisites: Sommerfeld's asymptotics of the Thomas–Fermi potential, semiclassical estimates with screened potentials, and a localization procedure for Hartree–Fock density matrices outside a ball.

## Sources

- Jan Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576. <https://doi.org/10.4007/annals.2003.158.509>
