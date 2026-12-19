# Mean ergodic theorem for measure-preserving flows

For a flow preserving a probability measure, time averages of a square-integrable observable converge in mean square to its orthogonal projection onto the flow-invariant observables. The limit is the constant phase average for every observable exactly when the flow is ergodic.

Let $(X, \mathcal F, \mu)$ be a probability space and $(\varphi_t)_{t \in \mathbb{R}}$ a measurable flow on $X$: the map $(t, x) \mapsto \varphi_t(x)$ is jointly measurable, $\varphi_0 = \mathrm{id}$, $\varphi_{s+t} = \varphi_s \circ \varphi_t$, and each $\varphi_t$ preserves $\mu$. On the real space $L^2(\mu)$ let $U_t f = f \circ \varphi_t$ be the [Koopman operator](koopman.md) of $\varphi_t$, and assume $t \mapsto U_t f$ is continuous for every $f$. Let

$$
\mathcal I = \{ f \in L^2(\mu) : U_t f = f \text{ for every } t \in \mathbb{R} \},
$$

a closed subspace, and $P$ the orthogonal projection onto $\mathcal I$. Call the flow ergodic if every measurable $A$ with $\mu(\varphi_t^{-1} A \,\triangle\, A) = 0$ for all $t$ has $\mu(A) \in \{0, 1\}$.

1. For every $f \in L^2(\mu)$, with the integral taken in $L^2(\mu)$,

    $$
    \frac{1}{T} \int_0^T U_t f \, dt \longrightarrow P f \quad \text{in } L^2(\mu) \text{ as } T \to \infty .
    $$

2. The flow is ergodic if and only if $\mathcal I$ consists of the constant functions, if and only if $P f = \int_X f \, d\mu$ for every $f \in L^2(\mu)$.

## Sources

- J. von Neumann, "Proof of the Quasi-Ergodic Hypothesis", *Proceedings of the National Academy of Sciences* 18 (1932), 70–82. [doi:10.1073/pnas.18.1.70](https://doi.org/10.1073/pnas.18.1.70)
- B. O. Koopman, "Hamiltonian Systems and Transformation in Hilbert Space", *Proceedings of the National Academy of Sciences* 17 (1931), 315–318. [doi:10.1073/pnas.17.5.315](https://doi.org/10.1073/pnas.17.5.315)
- G. D. Birkhoff, "Proof of the Ergodic Theorem", *Proceedings of the National Academy of Sciences* 17 (1931), 656–660. [doi:10.1073/pnas.17.2.656](https://doi.org/10.1073/pnas.17.2.656)
