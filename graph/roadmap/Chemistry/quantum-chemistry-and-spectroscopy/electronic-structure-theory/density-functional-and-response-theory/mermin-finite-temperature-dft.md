# Mermin Finite-Temperature Density Functional Theorem

At fixed temperature $T>0$ and chemical potential $\mu$, the grand canonical equilibrium density of an electron system determines the combination $v-\mu$ of external potential and chemical potential, and the grand potential is the minimum of a density functional attained exactly at the equilibrium density.

Work in the electronic Fock space $\mathcal{F}$ with number operator $\hat N$, kinetic energy $\hat T$, Coulomb repulsion $\hat W=\sum_{i<j}|\mathbf r_i-\mathbf r_j|^{-1}$ and, for a real external potential $v$, the Hamiltonian $\hat H_v=\hat T+\hat W+\sum_i v(\mathbf r_i)$ (atomic units). Fix $\beta=1/(k_BT)\in(0,\infty)$ and $\mu\in\mathbb R$. Let $\mathcal V$ be a class of real potentials such that, for every $v\in\mathcal V$, $\hat H_v-\mu\hat N$ is self-adjoint and bounded below and the partition function $Z_v=\operatorname{Tr}e^{-\beta(\hat H_v-\mu\hat N)}$ is finite (for example confining potentials on a bounded domain). For a density matrix $\Gamma\ge0$ on $\mathcal F$ with $\operatorname{Tr}\Gamma=1$ and finite energy and entropy, put

$$
\Omega_{v}[\Gamma]=\operatorname{Tr}\Big(\Gamma\big(\hat H_v-\mu\hat N+\beta^{-1}\ln\Gamma\big)\Big),
$$

and let $n_\Gamma(\mathbf r)$ be its one-particle density. The Gibbs state is $\Gamma_v=Z_v^{-1}e^{-\beta(\hat H_v-\mu\hat N)}$, with grand potential $\Omega_v=-\beta^{-1}\ln Z_v$ and equilibrium density $n_v=n_{\Gamma_v}$. Assume $\int|v-v'|\,n_\Gamma\,d\mathbf r<\infty$ for all states and potentials compared below.

**Theorem.** (i) (Gibbs principle) $\Omega_v[\Gamma]\ge\Omega_v$ for every admissible $\Gamma$, with equality if and only if $\Gamma=\Gamma_v$. (ii) (Uniqueness) If $v,v'\in\mathcal V$ and $v\ne v'$ on a set of positive measure, then $n_v\ne n_{v'}$; that is, at fixed $\beta$ and $\mu$ the equilibrium density determines $v$, and if $\mu$ is also allowed to vary it determines $v-\mu$, so $v$ up to an additive constant absorbed into $\mu$. (iii) (Variational principle) For densities $n=n_{v'}$ with $v'\in\mathcal V$, define $F_\beta[n]=\operatorname{Tr}\big(\Gamma_{v'}(\hat T+\hat W+\beta^{-1}\ln\Gamma_{v'})\big)$, well defined by (ii), and

$$
\Omega_{v}[n]=F_\beta[n]+\int\big(v(\mathbf r)-\mu\big)\,n(\mathbf r)\,d\mathbf r .
$$

Then $\Omega_v[n]\ge\Omega_v$ for every such $n$, with equality if and only if $n=n_v$.

## Context

This is the thermal counterpart of the Hohenberg-Kohn theorem and is the foundation of finite-temperature and warm-dense-matter density functional theory. Because the chemical potential is fixed, the theorem determines $v-\mu$ rather than $v$ modulo constants, a point often blurred in informal statements.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is the Gibbs variational principle: $\Omega_v[\Gamma]-\Omega_v=\beta^{-1}S(\Gamma\|\Gamma_v)$, the relative entropy, which is nonnegative and vanishes only at $\Gamma=\Gamma_v$ (Klein's inequality). For (ii), if $v\ne v'$ then $\Gamma_v\ne\Gamma_{v'}$, since equal Gibbs states would force $\sum_i(v-v')(\mathbf r_i)$ to be a constant operator on $\mathcal F$, and the vacuum and one-particle sectors make that constant and then $v-v'$ vanish. Strict Gibbs inequalities with trial states $\Gamma_{v'}$ and $\Gamma_v$ give $\Omega_{v'}+\int(v-v')n_{v'}>\Omega_v$ and $\Omega_v+\int(v'-v)n_v>\Omega_{v'}$; if $n_v=n_{v'}$, adding them yields the contradiction $0>0$. Part (iii) is (i) restricted to Gibbs states. Prerequisites are trace-class functional calculus on Fock space, Klein's inequality for unbounded operators with finite partition function, and the identification of $\operatorname{Tr}\Gamma\sum_iv(\mathbf r_i)$ with $\int v\,n_\Gamma$.

## Sources

- N. D. Mermin, Thermal properties of the inhomogeneous electron gas, Phys. Rev. 137 (1965) A1441-A1443. [doi:10.1103/PhysRev.137.A1441](https://doi.org/10.1103/PhysRev.137.A1441)
