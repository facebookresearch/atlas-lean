# Odd-dimension discrete Wigner negativity and the mana magic monotone

For odd dimension $d$, the discrete Wigner function $W_\rho(\mathbf{u}) = d^{-n}\operatorname{Tr}(A_{\mathbf{u}}\rho)$ is nonnegative on stabilizer states, and, for odd prime $d$, its logarithmic negativity, the mana $\mathcal{M}(\rho) = \ln\sum_{\mathbf{u}} |W_\rho(\mathbf{u})|$, is additive, vanishes on stabilizer mixtures and does not increase on average under stabilizer operations.

Let $d \ge 3$ be odd (an odd prime in clause (2)) and let $n \ge 1$. For each phase-space point $\mathbf{u} = (\mathbf{q}, \mathbf{p}) \in \mathbb{Z}_d^{2n}$, let $T_{\mathbf{u}}$ be the discrete Heisenberg–Weyl displacement operator and let $A_{\mathbf{u}} = T_{\mathbf{u}} A_{\mathbf{0}} T_{\mathbf{u}}^\dagger$ ($A_{\mathbf{0}} = \frac{1}{d^n} \sum_{\mathbf{v}} T_{\mathbf{v}}$) be the phase-point operator. The *discrete Wigner function* of a density operator $\rho$ on $(\mathbb{C}^d)^{\otimes n}$ is

$$
W_\rho(\mathbf{u}) = \frac{1}{d^n} \operatorname{Tr}\bigl(A_{\mathbf{u}} \rho\bigr) \in \mathbb{R}, \qquad \sum_{\mathbf{u} \in \mathbb{Z}_d^{2n}} W_\rho(\mathbf{u}) = 1,
$$

and its *mana* (Veitch–Mousavian–Gottesman–Emerson 2014, Section 3) is

$$
\mathcal{M}(\rho) = \ln \sum_{\mathbf{u} \in \mathbb{Z}_d^{2n}} \bigl|W_\rho(\mathbf{u})\bigr| \ge 0.
$$

(Gross 2006, Theorem 2; Veitch–Mousavian–Gottesman–Emerson 2014, Section 4.1, Theorems 4 and 5)

**(1) Discrete Hudson theorem and nonnegativity.** A pure state $|\psi\rangle \in (\mathbb{C}^d)^{\otimes n}$ has nonnegative discrete Wigner function ($W_{|\psi\rangle\langle\psi|}(\mathbf{u}) \ge 0$ for all $\mathbf{u}$) if and only if $|\psi\rangle$ is a stabilizer state (Gross 2006); consequently $\mathcal{M}(\rho) = 0$ for every mixture of stabilizer states.

**(2) Additivity and monotonicity under stabilizer operations.** For odd prime $d$, mana is strictly additive on tensor products, $\mathcal{M}(\rho \otimes \sigma) = \mathcal{M}(\rho) + \mathcal{M}(\sigma)$, invariant under Clifford unitaries, and does not increase on average under stabilizer operations: if a stabilizer protocol applied to $\rho$ yields the state $\sigma_i$ with probability $p_i$, then $\mathcal{M}(\rho) \ge \sum_i p_i \mathcal{M}(\sigma_i)$ (a post-selected outcome may have larger mana). In particular, a stabilizer protocol that outputs $m$ copies of a state $\sigma$ from copies of $\rho$ with $\mathcal{M}(\rho) > 0$ consumes on average $\mathbb{E}[n] \ge m\, \mathcal{M}(\sigma)/\mathcal{M}(\rho)$ copies of $\rho$ (Veitch et al. 2014, Theorem 5), and states with $\mathcal{M}(\rho) = 0$ cannot be distilled into states with positive mana.

## Proof sketch

For odd $d$, the phase-point operators satisfy $\operatorname{Tr}(A_{\mathbf{u}} A_{\mathbf{v}}) = d^n \delta_{\mathbf{u}, \mathbf{v}}$, $A_{\mathbf{u} \oplus \mathbf{v}} = A_{\mathbf{u}} \otimes A_{\mathbf{v}}$ across tensor products (giving $W_{\rho \otimes \sigma}(\mathbf{u}, \mathbf{v}) = W_\rho(\mathbf{u}) W_\sigma(\mathbf{v})$ and hence exact additivity of $\sum |W|$ and $\mathcal{M}$), and Clifford covariance $U A_{\mathbf{u}} U^\dagger = A_{S \mathbf{u} + \mathbf{a}}$ (giving Clifford invariance). Every stabilizer channel maps phase-point operators into convex combinations of phase-point operators, so the $\ell_1$-norm $\sum |W_\rho(\mathbf{u})|$ cannot increase under stabilizer operations, proving monotonicity of $\mathcal{M}(\rho)$.

## Depends on

- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Correctability criterion for stabilizer codes](../correctability-criterion-for-stabilizer-codes.md)
- [Distance of a stabilizer code](../distance-of-a-stabilizer-code.md)

## Proof depends on

- [Gottesman–Knill theorem](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/gottesmanknill-theorem.md)

## Sources

- D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006), 122107, Theorem 2 (numbering of arXiv:quant-ph/0602001v3). <https://doi.org/10.1063/1.2393152>
- V. Veitch, S. A. Hamed Mousavian, D. Gottesman and J. Emerson, *The resource theory of stabilizer quantum computation*, New J. Phys. 16 (2014), 013009, Section 4.1, Theorems 4 and 5. <https://doi.org/10.1088/1367-2630/16/1/013009>
