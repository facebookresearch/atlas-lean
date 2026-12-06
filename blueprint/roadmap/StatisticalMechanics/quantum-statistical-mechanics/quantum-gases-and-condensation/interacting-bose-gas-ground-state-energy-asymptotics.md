# Lieb–Yngvason ground-state energy asymptotics of a dilute 3D Bose gas

For a three-dimensional gas of $N$ bosons interacting through a nonnegative, radial, finite-range pair potential of scattering length $a > 0$, the ground-state energy per particle in the dilute limit $\rho a^3 \to 0$ is asymptotically $4\pi a \rho$.

Let $v : \mathbb{R}^3 \to [0, +\infty)$ be a real-valued, nonnegative, radial, measurable pair potential with $\int_R^\infty v(r) r^2\,dr < \infty$ for some $R$ (in particular, of finite range), with positive $s$-wave scattering length $a = a(v) > 0$. In units with $\hbar^2 / (2m) = 1$, consider the $N$-boson Hamiltonian on the symmetric subspace $L^2_{\mathrm{sym}}([0, L]^{3N})$:

$$
H_{N,L} = -\sum_{i=1}^{N} \Delta_{x_i} + \sum_{1 \le i < j \le N} v(x_i - x_j),
$$

with Dirichlet (or Neumann) boundary conditions and thermodynamic ground-state energy per particle

$$
e_0(\rho) = \lim_{\substack{N, L \to \infty \\ N/L^3 \to \rho}} \frac{E_0(N, L)}{N}.
$$

**Theorem (Dyson, 1957; Lieb–Yngvason, 1998).** In the dilute regime $\rho a^3 \to 0$,

$$
\lim_{\rho a^3 \to 0} \frac{e_0(\rho)}{4\pi a \rho} = 1.
$$

Specifically, Dyson (1957) proved the upper bound $e_0(\rho) \le 4\pi a \rho (1 + O((\rho a^3)^{1/3}))$ for hard spheres with the trial function $\prod_i f(t_i)$, where $t_i$ is the distance from $x_i$ to the nearest of $x_1, \dots, x_{i-1}$ (extended to general nonnegative potentials in Lieb–Seiringer–Solovej–Yngvason, Chapter 2), and Lieb and Yngvason (1998) proved the matching lower bound via Dyson's lemma and Temple's inequality in localized boxes: $e_0(\rho) \ge 4\pi a \rho (1 - C (\rho a^3)^{1/17})$ for potentials of finite range, and $e_0(\rho) \ge 4\pi a \rho (1 - o(1))$ in general. (The second-order Lee–Huang–Yang correction $\frac{128}{15\sqrt{\pi}}(\rho a^3)^{1/2}$ was later established in Yau–Yin 2009 and Fournais–Solovej 2020.)

## Depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): two-body $s$-wave scattering length $a(v)$
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): bosonic symmetric wave-function space

## Proof depends on

- [Scattering length](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/a.md): scattering solution characterizing $a(v)$
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): symmetric $N$-boson trial-state structure

## Background

- [Finite-size scaling, condensed pressure, and dimensional threshold of ideal BEC](bose-einstein-condensation-in-three-dimensions.md): ideal 3D Bose gas baseline
- [Lee–Huang–Yang lower bound for dilute Bose gases](../../../Analysis/operator-theory/spectral-theory/ground-state-energy-of-dilute-bose-gases/theorem-1-2.md): second-order Lee–Huang–Yang lower bound of Fournais–Solovej
- [Ground-state condensation for the dilute hard-sphere gas](../../gibbs-states-and-phase-transitions/dilute-hard-sphere-ground-state-condensation.md): dilute hard-sphere ground-state condensation criterion

## Expansion

Expand into: (1) variational characterization of the scattering length $a(v)$ and scattering solution $f_0$; (2) Dyson's variational upper bound with the nearest-neighbour product $\prod_i f(t_i)$, $e_0(\rho) \le 4\pi a\rho(1 + o(1))$ for general nonnegative radial potentials; (3) Dyson's lemma replacing the short-range potential $v$ by a soft long-range potential $U_R$ at the cost of part of the kinetic energy; (4) localization into Neumann boxes of size $\ell \ll (\rho a)^{-1/2}$ and Temple's eigenvalue lower bound yielding $e_0(\rho) \ge 4\pi a\rho(1 - C(\rho a^3)^{1/17})$ for finite range.

## Sources

- E. H. Lieb and J. Yngvason, "Ground state energy of the low density Bose gas", *Physical Review Letters* 80 (1998), 2504–2507, Theorem 1, [doi:10.1103/PhysRevLett.80.2504](https://doi.org/10.1103/PhysRevLett.80.2504).
- F. J. Dyson, "Ground-state energy of a hard-sphere gas", *Physical Review* 106 (1957), 20–26, [doi:10.1103/PhysRev.106.20](https://doi.org/10.1103/PhysRev.106.20).
- E. H. Lieb, R. Seiringer, J. P. Solovej, and J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, Oberwolfach Seminars 34, Birkhäuser, 2005, Chapter 2, [doi:10.1007/b137508](https://doi.org/10.1007/b137508).
- H.-T. Yau and J. Yin, "The second order upper bound for the ground energy of a Bose gas", *Journal of Statistical Physics* 136 (2009), 453–503, [doi:10.1007/s10955-009-9792-3](https://doi.org/10.1007/s10955-009-9792-3).
- S. Fournais and J. P. Solovej, "The energy of dilute Bose gases", *Annals of Mathematics* 192 (2020), 893–976, [doi:10.4007/annals.2020.192.3.5](https://doi.org/10.4007/annals.2020.192.3.5).
