# Indirect Coulomb energy at fixed density

Fix an integer $N\ge 1$ and a nonnegative $\rho\in L^1(\mathbb R^3)\cap L^{4/3}(\mathbb R^3)$ with $\int_{\mathbb R^3}\rho\,dx=N$ and finite direct Coulomb energy $D(\rho)$. Let $\mathcal P_N(\rho)$ consist of the permutation-invariant probability measures on $(\mathbb R^3)^N$ with every coordinate marginal equal to $\rho\,dx/N$.

The **indirect energy at fixed density** is the infimum of the state energies over that class:

$$
E_{\mathrm{ind}}[\rho]=\inf_{\mathbb P\in\mathcal P_N(\rho)}\mathcal E_{\mathrm{ind}}[\mathbb P].
$$

The infimum is taken in the extended real line; the definition does not require a minimizing state.

## Depends on

- [Indirect Coulomb energy of a state](indirect-coulomb-energy.md): direct term and state energy
- [Equal-marginal coupling](../../../MeasureTheory/optimal-transport/monge-minimizers-for-multimarginal-coulomb-trans/is-equal-marginal-coupling.md): marginal constraint
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): infimum

## Proof depends on

None.

## Sources

- [Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Improved Lieb-Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. (2022); numbers from arXiv:2203.12473v3, §1, Eqs. (1)–(4), especially Eq. (3)][lewin2022improved] (not read; unverified).

[lewin2022improved]: https://arxiv.org/abs/2203.12473v3
