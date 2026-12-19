# Solovej's asymptotic neutrality theorem for Hartree–Fock atoms

In Hartree–Fock theory a nucleus of any charge $Z$ binds fewer than $Z+C$ electrons for a universal constant $C$, and the ionization energy of neutral Hartree–Fock atoms is bounded by a universal constant: heavy Hartree–Fock atoms are asymptotically neutral.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q=2$ spin states, and a single nucleus of charge $Z > 0$ at the origin. For integers $N\ge1$ let $\mathcal E^{\mathrm{HF}}_Z$ be the Hartree–Fock functional of the atom (as in the Lieb–Simon existence theorem, with $V(x)=Z/|x|$ and $U=0$) on orthonormal $N$-tuples in $H^1(\mathbb R^3;\mathbb C^2)$, and $E^{\mathrm{HF}}(N,Z)$ its infimum, with $E^{\mathrm{HF}}(0,Z)=0$. Say that $(N,Z)$ binds if the infimum $E^{\mathrm{HF}}(N,Z)$ is attained.

Theorem. There is a universal constant $C > 0$ such that:

1. for all real $Z > 0$ and integers $N\ge Z+C$, the pair $(N,Z)$ does not bind;
2. for every integer $Z\ge1$, the ionization energy of the neutral atom satisfies $0\le E^{\mathrm{HF}}(Z-1,Z)-E^{\mathrm{HF}}(Z,Z)\le C$.

## Context

Research. This resolves the Hartree–Fock version of the ionization conjecture; Solovej wrote that the corresponding results for the full Schrödinger theory were still open (p. 511), and the sharp form of the many-body question is the [sharp ionization conjecture](../../../Physics/quantum-mechanics/sharp-ionization-conjecture.md). Part 1 is Solovej's Theorem 3.6 and part 2 his Theorem 3.8; the lower bound $0$ in part 2 holds because $N\mapsto E^{\mathrm{HF}}(N,Z)$ is nonincreasing (his Remark 3.3). By the Lieb–Simon existence theorem, $(N,Z)$ binds whenever $N < Z+1$, so the maximal number of bound Hartree–Fock electrons lies in $[Z, Z+C)$ up to rounding. Solovej also proved that the radius of a neutral Hartree–Fock atom enclosing all but $\nu$ electrons stays bounded as $Z\to\infty$, with asymptotics $2^{-1/3}3^{4/3}\pi^{2/3}\nu^{-1/3}+o(\nu^{-1/3})$ as $\nu\to\infty$ (Theorem 1.5); the corresponding statement for the full Schrödinger model is the [generalized outer radii statement](../../../Physics/quantum-mechanics/generalized-outer-radii-neutral-coulomb-atoms.md), and ionization energies of the full model are the subject of the [generalized ionization-energy asymptotics](../../../Physics/quantum-mechanics/generalized-ionization-energy-coulomb-atom.md). The key estimate is the potential estimate, his Theorem 1.4.

## Depends on

- [Lieb–Simon existence theorem for Hartree–Fock ground states](lieb-simon-hartree-fock-existence-theorem.md)

## Proof depends on

- [Lieb–Simon existence theorem for Hartree–Fock ground states](lieb-simon-hartree-fock-existence-theorem.md)
- [Lieb–Simon asymptotic exactness theorem for Thomas–Fermi theory](../thomas-fermi-theory-and-heavy-atoms/lieb-simon-asymptotic-exactness-of-thomas-fermi.md)
- [Lieb's variational principle for Hartree–Fock theory](lieb-variational-principle-for-hartree-fock.md)

## Expansion

The key estimate compares the Hartree–Fock mean-field potential with the Thomas–Fermi potential at every distance from the nucleus: Solovej proves by induction over scales that the screened nuclear potential $\Phi_r$, the nuclear potential minus the potential of the electrons inside radius $r$, satisfies $|\Phi_r^{\mathrm{HF}}-\Phi_r^{\mathrm{TF}}|\le C r^{-4+\varepsilon}$ for $r$ in an intermediate range, using semiclassical estimates on each scale and the fact that the Thomas–Fermi potential is $\sim r^{-4}$ (Sommerfeld asymptotics). Outside a universal radius, the screened charge is then universally bounded, and multiplying the Hartree–Fock equation for the outermost orbitals by a suitable weight (as in Lieb's excess-charge argument) bounds the excess charge and the ionization energy. Missing prerequisites: Sommerfeld's asymptotics of the Thomas–Fermi potential, semiclassical estimates with screened potentials, and a localization procedure for Hartree–Fock density matrices outside a ball.

## Sources

- Jan Philip Solovej, *The ionization conjecture in Hartree–Fock theory*, Annals of Mathematics 158 (2003), no. 2, 509–576, §1, Theorems 1.4 and 1.5, and §3, Remark 3.3, Theorem 3.6 and Theorem 3.8; numbers from arXiv:math-ph/0012026v3. <https://doi.org/10.4007/annals.2003.158.509>
