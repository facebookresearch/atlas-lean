# Kohn-Sham Ionization-Potential Theorem

For the exact Kohn-Sham potential vanishing at infinity, the highest occupied Kohn-Sham eigenvalue of a finite $N$-electron system equals minus its first ionization energy, because the Kohn-Sham and interacting densities must share the same exponential decay rate.

Consider a finite system of $N$ electrons with nondegenerate ground state, density $n$, and first ionization energy $I=E_{N-1}-E_N>0$. For a density $\rho$ write $\bar\rho(r)=\int_{S^2}\rho(r\hat{\mathbf r})\,d\hat{\mathbf r}$ for its spherical integral. Hypotheses: (H1) the interacting density decays at the ionization rate,

$$
\lim_{r\to\infty}\frac{\ln\bar n(r)}{r}=-2\sqrt{2I};
$$

(H2) $n=\sum_{i=1}^N|\phi_i|^2$ for the occupied orbitals of a Kohn-Sham Hamiltonian $-\tfrac12\nabla^2+v_s$ whose potential satisfies $v_s(\mathbf r)\to0$ as $r\to\infty$ (equivalently the exchange-correlation potential vanishes at infinity), with occupied eigenvalues $\varepsilon_1\le\dots\le\varepsilon_N=\varepsilon_H<0$; (H3) the highest occupied orbitals decay at their natural rate, $\lim_{r\to\infty}r^{-1}\ln\overline{|\phi_H|^2}(r)=-2\sqrt{-2\varepsilon_H}$ for at least one orbital at level $\varepsilon_H$.

**Theorem.** Under (H1)-(H3), $\varepsilon_H=-I$. Equivalently, the exact density and the highest occupied Kohn-Sham orbital density share the decay rate $e^{-2\sqrt{2I}\,r}$ up to subexponential factors.

## Context

This is one of the few exact statements giving a Kohn-Sham eigenvalue a direct physical meaning, and it is the target of ionization-potential tuning of range-separated hybrids. It holds only for the exact functional with the stated zero of potential.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because $v_s\to0$, each Kohn-Sham bound state with eigenvalue $\varepsilon<0$ obeys an Agmon-type upper bound $|\phi(\mathbf r)|\le C_\delta e^{-(1-\delta)\sqrt{-2\varepsilon}\,r}$ for every $\delta>0$. Hence the Kohn-Sham density is dominated at large $r$ by orbitals at level $\varepsilon_H$, and (H3) gives $\lim r^{-1}\ln\bar n(r)=-2\sqrt{-2\varepsilon_H}$, since lower levels decay strictly faster and the spherical integrals of nonnegative terms add. Comparing with (H1) yields $\sqrt{-2\varepsilon_H}=\sqrt{2I}$. The many-body input (H1) is the Katriel-Davidson asymptotics, whose upper-bound half follows from exponential decay estimates for $N$-body eigenfunctions below the ionization threshold. Prerequisites are Agmon decay estimates for one-body Schrödinger operators with vanishing potentials, the corresponding many-body decay bounds, and the matching lower bounds assumed in (H1) and (H3).

## Sources

- C.-O. Almbladh and U. von Barth, Exact results for the charge and spin densities, exchange-correlation potentials, and density-functional eigenvalues, Phys. Rev. B 31 (1985) 3231-3244. [doi:10.1103/PhysRevB.31.3231](https://doi.org/10.1103/PhysRevB.31.3231)
- J. Katriel and E. R. Davidson, Asymptotic behavior of atomic and molecular wave functions, Proc. Natl. Acad. Sci. USA 77 (1980) 4403-4406. [doi:10.1073/pnas.77.8.4403](https://doi.org/10.1073/pnas.77.8.4403)
