# Continuous-time worldline Dyson expansion

Expanding $e^{-\beta(H_0 + V)}$ in the interaction picture produces an exact continuous-time worldline integral over ordered imaginary-time kink sequences, removing Suzuki–Trotter discretization bias completely.

Let $H = H_0 + V$ on a finite-dimensional Hilbert space $\mathcal{H}$ with orthonormal basis $\{|z\rangle : z \in \Omega\}$ in which $H_0$ is diagonal ($H_0 |z\rangle = E_0(z) |z\rangle$) and $V$ is purely off-diagonal ($\langle z | V | z \rangle = 0$ for all $z \in \Omega$). Then for every $\beta > 0$, the exact quantum partition function admits the absolutely convergent continuous-time Dyson worldline expansion

$$
Z(\beta) = \sum_{n=0}^{\infty} (-1)^n \sum_{z_0, \dots, z_{n-1} \in \Omega} \left(\prod_{k=0}^{n-1} \langle z_{k+1} | V | z_k \rangle\right) \int_{0 < \tau_1 < \dots < \tau_n < \beta} \exp\!\left(-\sum_{k=0}^{n} (\tau_{k+1} - \tau_k) E_0(z_k)\right) d\tau_1 \cdots d\tau_n,
$$

with conventions $z_n := z_0$, $\tau_0 := 0$, $\tau_{n+1} := \beta$, and the $n = 0$ term equal to $\sum_{z_0 \in \Omega} e^{-\beta E_0(z_0)}$. Each term corresponds to a piecewise-constant periodic worldline $z : [0, \beta) \to \Omega$ with $n$ jumps at imaginary times $\tau_1 < \dots < \tau_n$.

## Proof sketch

Define $U(\tau) = e^{\tau H_0} e^{-\tau(H_0 + V)}$, which satisfies the linear Volterra equation $U(\beta) = I - \int_0^\beta V_I(\tau) U(\tau) \, d\tau$ with $V_I(\tau) = e^{\tau H_0} V e^{-\tau H_0}$. Iterating the Volterra equation yields the norm-convergent Dyson series $e^{-\beta H} = e^{-\beta H_0} \sum_{n=0}^\infty (-1)^n \int_{0 < \tau_1 < \dots < \tau_n < \beta} V_I(\tau_n) \cdots V_I(\tau_1) \, d\tau_1 \cdots d\tau_n$; taking the trace in the eigenbasis of $H_0$ gives the stated formula.

## Depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Suzuki–Trotter path-integral QMC worldline mapping](suzuki-trotter-path-integral-worldline-mapping.md)

## Proof depends on

- [Finite-dimensional quantum partition function and thermal expectations](quantum-partition-function-and-thermal-expectations.md)
- [Suzuki–Trotter path-integral QMC worldline mapping](suzuki-trotter-path-integral-worldline-mapping.md)

## Sources

- N. V. Prokof'ev, B. V. Svistunov, and I. S. Tupitsyn, *Exact, complete, and universal continuous-time worldline Monte Carlo approach to the statistics of discrete quantum systems*, Journal of Experimental and Theoretical Physics 87(2) (1998), 310–321, §2, [DOI:10.1134/1.558661](https://doi.org/10.1134/1.558661).
- B. B. Beard and U.-J. Wiese, *Simulations of discrete quantum systems in continuous Euclidean time*, Physical Review Letters 77(25) (1996), 5130–5133, [DOI:10.1103/PhysRevLett.77.5130](https://doi.org/10.1103/PhysRevLett.77.5130).
