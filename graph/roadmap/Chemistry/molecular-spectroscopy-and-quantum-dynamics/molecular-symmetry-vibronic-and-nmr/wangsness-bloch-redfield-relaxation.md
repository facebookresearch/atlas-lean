# Wangsness-Bloch-Redfield Relaxation Superoperator

For a spin system weakly coupled to a rapidly fluctuating lattice, second-order perturbation theory gives a linear master equation for the spin density matrix with a relaxation tensor built from spectral densities; it preserves trace and Hermiticity and, with a quantum lattice, drives populations to Boltzmann.

Let $H_0=\sum_a E_a|a\rangle\langle a|$ be a spin Hamiltonian on a finite-dimensional space ($\hbar=1$, $\omega_{ab}=E_a-E_b$) and $H_1(t)$ a Hermitian random perturbation, stationary with zero mean and correlation functions $G_{aba'b'}(\tau)=\overline{\langle a|H_1(t)|b\rangle\langle b'|H_1(t+\tau)|a'\rangle}$ decaying on a time $\tau_c$. Assume $\|H_1\|\tau_c\ll1$ and a coarse-graining time $\Delta t$ with $\tau_c\ll\Delta t\ll T$, where $T$ is the relaxation time scale. Then, to second order in $H_1$ and neglecting dynamic frequency shifts, the interaction-picture density matrix $\sigma^*$ obeys

$$
\frac{d\sigma^*_{aa'}}{dt}=\sum_{b,b'}R_{aa'bb'}\,e^{i(\omega_{aa'}-\omega_{bb'})t}\,\sigma^*_{bb'},
$$

$$
R_{aa'bb'}=\tfrac12\Big[J_{aba'b'}(\omega_{a'b'})+J_{aba'b'}(\omega_{ab})-\delta_{a'b'}\sum_cJ_{cbca}(\omega_{cb})-\delta_{ab}\sum_cJ_{ca'cb'}(\omega_{cb'})\Big],
$$

with $J_{aba'b'}(\omega)=\int_{-\infty}^{\infty}G_{aba'b'}(\tau)e^{-i\omega\tau}d\tau$. The tensor satisfies $\sum_aR_{aabb'}=0$ for all $b,b'$ (trace conservation) and $\overline{R_{aa'bb'}}=R_{a'ab'b}$ (Hermiticity preservation). In the secular approximation only terms with $\omega_{aa'}=\omega_{bb'}$ are kept; if the spectrum of $H_0$ is nondegenerate with nondegenerate transition frequencies, populations then obey $\dot P_a=\sum_{b\neq a}(W_{ab}P_b-W_{ba}P_a)$ with $W_{ab}=J_{abab}(\omega_{ab})\ge0$. For a classical lattice $W_{ab}=W_{ba}$ and equal populations are stationary; for a quantum lattice at inverse temperature $\beta$ obeying detailed balance $W_{ab}=e^{-\beta\omega_{ab}}W_{ba}$, the Boltzmann populations $P_a\propto e^{-\beta E_a}$ are stationary, and unique if the graph of nonzero rates is connected.

## Context

Redfield theory is the general framework from which NMR and ESR relaxation rates, cross-relaxation, and relaxation interference are computed.

## Depends on

None.

## Proof depends on

None.

## Expansion

Integrate the interaction-picture Liouville equation twice and average, obtaining $\dot\sigma^*=-\int_0^\infty\overline{[H_1^*(t),[H_1^*(t-\tau),\sigma^*(t)]]}\,d\tau$ under the coarse-graining and Born assumptions. Expanding the double commutator in the eigenbasis and using stationarity yields the four terms of $R$. Trace conservation follows because the two positive terms cancel the two delta terms after summing over $a=a'$, and Hermiticity from $\overline{G_{aba'b'}(\tau)}=G_{a'b'ab}(-\tau)$-type symmetries. The secular population equation is a Markov chain; detailed balance gives Boltzmann stationarity and connectivity gives uniqueness by Perron-Frobenius. Prerequisites are the Born-Markov derivation with explicit error bounds, stochastic or quantum-lattice correlation functions, and the KMS condition.

## Sources

- R. K. Wangsness, F. Bloch, The Dynamical Theory of Nuclear Induction, Phys. Rev. 89, 728-739 (1953), [doi:10.1103/PhysRev.89.728](https://doi.org/10.1103/PhysRev.89.728)
- A. G. Redfield, On the Theory of Relaxation Processes, IBM J. Res. Dev. 1, 19-31 (1957), [doi:10.1147/rd.11.0019](https://doi.org/10.1147/rd.11.0019)
