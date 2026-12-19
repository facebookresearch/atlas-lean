# Schrieffer–Wolff Transformation from the Anderson to the Kondo Model

In the local-moment regime of the Anderson impurity model, a canonical transformation removing the hybridization to first order yields, at second order, an antiferromagnetic exchange coupling $J=2|V|^{2}U/[(-\varepsilon_d)(\varepsilon_d+U)]>0$ between the impurity spin and conduction electrons.

Let conduction states $k$ with energies $\varepsilon_k\in[-D,D]$ (measured from the Fermi energy $E_F=0$) and an impurity level $d$ with energy $\varepsilon_d$ and on-site repulsion $U>0$ form the Anderson model

$$
H=\sum_{k,\sigma}\varepsilon_kc^{\dagger}_{k\sigma}c_{k\sigma}+\varepsilon_d\sum_\sigma n_{d\sigma}+Un_{d\uparrow}n_{d\downarrow}+\sum_{k,\sigma}\left(V_kc^{\dagger}_{k\sigma}d_\sigma+\overline{V_k}\,d^{\dagger}_\sigma c_{k\sigma}\right).
$$

Assume the local-moment regime with nonresonant denominators, $\varepsilon_d+D<0<\varepsilon_d+U-D$, and write $H=H_0+H_V$ with $H_V$ the hybridization. Let $\mathbf S=\tfrac12\sum_{\sigma\sigma'}d^{\dagger}_\sigma\boldsymbol\tau_{\sigma\sigma'}d_{\sigma'}$, with $\boldsymbol\tau$ the Pauli matrices, and let $P_1$ project onto impurity occupancy $n_d=1$.

**Theorem.** There is an anti-Hermitian $S$, linear in $V$, with $[H_0,S]=H_V$, such that $e^{S}He^{-S}=H_0+\tfrac12[S,H_V]+O(V^{3})$ and

$$
P_1\Big(H_0+\tfrac12[S,H_V]\Big)P_1=P_1\Big(H_{\rm band}+\varepsilon_d+\sum_{k,k'}J_{kk'}\,\mathbf S\cdot\tfrac12\sum_{\sigma\sigma'}c^{\dagger}_{k\sigma}\boldsymbol\tau_{\sigma\sigma'}c_{k'\sigma'}+\sum_{k,k'}K_{kk'}\sum_\sigma c^{\dagger}_{k\sigma}c_{k'\sigma}\Big)P_1 ,
$$

with $H_{\rm band}$ the conduction term, a potential-scattering coefficient $K_{kk'}$, and

$$
J_{kk'}=\overline{V_{k'}}V_k\Big[\frac{1}{\varepsilon_k-\varepsilon_d}+\frac{1}{\varepsilon_{k'}-\varepsilon_d}+\frac{1}{\varepsilon_d+U-\varepsilon_k}+\frac{1}{\varepsilon_d+U-\varepsilon_{k'}}\Big].
$$

In particular, for $k,k'$ at the Fermi energy and $V_k=V$,

$$
J=\frac{2|V|^{2}U}{(-\varepsilon_d)(\varepsilon_d+U)}>0 .
$$

## Context

The Schrieffer–Wolff transformation shows that localized moments of transition-metal or rare-earth impurities, and of radicals or quantum dots in molecular junctions, couple antiferromagnetically to conduction electrons, which is the origin of the Kondo effect and zero-bias anomalies.

## Depends on

None.

## Proof depends on

None.

## Expansion

Choose $S=\sum_{k\sigma}\big[\tfrac{V_k(1-n_{d\bar\sigma})}{\varepsilon_k-\varepsilon_d}+\tfrac{V_kn_{d\bar\sigma}}{\varepsilon_k-\varepsilon_d-U}\big]c^{\dagger}_{k\sigma}d_\sigma-\text{h.c.}$, which solves $[H_0,S]=H_V$ because $H_0$ is diagonal in impurity occupancy; the nonresonance hypothesis keeps all denominators nonzero. The Baker–Campbell–Hausdorff expansion gives $e^{S}He^{-S}=H_0+\tfrac12[S,H_V]+O(V^{3})$. Evaluating the commutator, projecting onto $n_d=1$ and rewriting the spin-flip and spin-diagonal terms with the identity $S^{+}s^{-}+S^{-}s^{+}+2S^zs^z=2\mathbf S\cdot\mathbf s$ yields the exchange and potential-scattering terms; terms changing $n_d$ by two drop out under $P_1$. Prerequisites are the commutator algebra of fermionic operators with occupation projectors, a controlled remainder estimate for the truncated expansion on the relevant low-energy subspace, and the spin identity.

## Sources

- J. R. Schrieffer, P. A. Wolff, Relation between the Anderson and Kondo Hamiltonians, Phys. Rev. 149 (1966) 491–492. [doi:10.1103/PhysRev.149.491](https://doi.org/10.1103/PhysRev.149.491)
- P. W. Anderson, Localized magnetic states in metals, Phys. Rev. 124 (1961) 41–53. [doi:10.1103/PhysRev.124.41](https://doi.org/10.1103/PhysRev.124.41)
