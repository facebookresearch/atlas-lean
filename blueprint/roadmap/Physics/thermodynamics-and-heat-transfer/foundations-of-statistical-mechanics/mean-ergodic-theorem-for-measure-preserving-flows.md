# Mean ergodic theorem for measure-preserving flows

For a flow preserving a probability measure, such as a Hamiltonian flow on a normalized energy shell, time averages of a square-integrable observable converge in mean square to its orthogonal projection onto the flow-invariant observables. The limit is the constant phase average for every observable exactly when the flow is ergodic.

Let $(X, \mathcal F, \mu)$ be a probability space and $(\varphi_t)_{t \in \mathbb{R}}$ a measurable flow on $X$: the map $(t, x) \mapsto \varphi_t(x)$ is jointly measurable, $\varphi_0 = \mathrm{id}$, $\varphi_{s+t} = \varphi_s \circ \varphi_t$, and each $\varphi_t$ preserves $\mu$. On the real space $L^2(\mu)$ let $U_t f = f \circ \varphi_t$ be the [Koopman operator](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/koopman.md) of $\varphi_t$, and assume $t \mapsto U_t f$ is continuous for every $f$. Let

$$
\mathcal I = \{ f \in L^2(\mu) : U_t f = f \text{ for every } t \in \mathbb{R} \},
$$

a closed subspace, and $P$ the orthogonal projection onto $\mathcal I$. Call the flow ergodic if every measurable $A$ with $\mu(\varphi_t^{-1} A \,\triangle\, A) = 0$ for all $t$ has $\mu(A) \in \{0, 1\}$.

1. For every $f \in L^2(\mu)$, with the integral taken in $L^2(\mu)$,

    $$
    \frac{1}{T} \int_0^T U_t f \, dt \longrightarrow P f \quad \text{in } L^2(\mu) \text{ as } T \to \infty .
    $$

2. The flow is ergodic if and only if $\mathcal I$ consists of the constant functions, if and only if $P f = \int_X f \, d\mu$ for every $f \in L^2(\mu)$.

Example. For a $C^2$ Hamiltonian $H$ on $\mathbb{R}^{2n}$ and a regular value $E$ with compact level set $\Sigma_E = H^{-1}(E)$, the Hamiltonian flow restricted to $\Sigma_E$ preserves the normalized microcanonical measure $\mu_E \propto d\sigma / |\nabla H|$ (a consequence of Liouville's theorem). Part 2 then says that time averages of every $f \in L^2(\mu_E)$ converge in mean to the microcanonical average exactly when the flow on $\Sigma_E$ is ergodic.

Von Neumann's 1932 title speaks of the quasi-ergodic hypothesis. What the theorem proves is the reduction: equality of time and phase averages, in mean, is equivalent to metric transitivity (ergodicity) of the flow. It does not prove that any particular Hamiltonian flow is ergodic, and it says nothing about convergence along individual trajectories, which is Birkhoff's pointwise theorem.

## Depends on

- [Koopman operator](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/koopman.md)

## Proof depends on

- [Koopman operator](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/koopman.md)
- [Von Neumann's mean ergodic theorem](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md)

## Expansion

Each $U_t$ is an isometry with inverse $U_{-t}$, so unitary. Reduction to discrete time: for $T = N + r$ with $N \in \mathbb{N}$ and $0 \le r < 1$, put $g = \int_0^1 U_s f \, ds$; then $\frac1T \int_0^T U_t f \, dt = \frac{N}{T} \cdot \frac1N \sum_{k<N} U_1^k g + R_T$ with $\|R_T\| \le \|f\|/T$. The discrete [mean ergodic theorem](../../../Dynamics/ergodic-theory/von-neumann-mean-ergodic-theorem/tendsto-birkhoff-average-koopman.md) for the time-one map gives convergence to $P_1 g$, where $P_1$ projects onto the fixed space $V$ of $U_1$. Every $U_s$ commutes with $U_1$, hence with $P_1$, so $P_1 g = Q P_1 f$ with $Q = \int_0^1 U_s \, ds$ restricted to $V$. On $V$ the group $s \mapsto U_s$ is $1$-periodic, so $U_t Q = Q$ for every $t$ (range of $Q$ inside $\mathcal I$), $Q$ is the identity on $\mathcal I \subseteq V$, and $Q^* = \int_0^1 U_{-s} \, ds = Q$; a self-adjoint operator with these properties is the orthogonal projection onto $\mathcal I$, so $Q P_1 = P$. For part 2, the level sets $\{f > c\}$ of an invariant $f$ are invariant modulo null sets, so ergodicity forces $f$ to be almost everywhere constant; conversely the indicator of an invariant set lies in $\mathcal I$. Then $P f = \langle f, 1 \rangle 1$. Strong continuity of $t \mapsto U_t$ holds automatically for measurable flows on standard spaces, but it is kept as a hypothesis here. The microcanonical example additionally needs Liouville's theorem and the coarea formula.

## Sources

- J. von Neumann, "Proof of the Quasi-Ergodic Hypothesis", *Proceedings of the National Academy of Sciences* 18 (1932), 70–82. [doi:10.1073/pnas.18.1.70](https://doi.org/10.1073/pnas.18.1.70)
- B. O. Koopman, "Hamiltonian Systems and Transformation in Hilbert Space", *Proceedings of the National Academy of Sciences* 17 (1931), 315–318. [doi:10.1073/pnas.17.5.315](https://doi.org/10.1073/pnas.17.5.315)
- G. D. Birkhoff, "Proof of the Ergodic Theorem", *Proceedings of the National Academy of Sciences* 17 (1931), 656–660. [doi:10.1073/pnas.17.2.656](https://doi.org/10.1073/pnas.17.2.656)
