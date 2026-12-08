# Heisenberg adjoint Lindbladian and dissipation inequality

The Hilbert–Schmidt dual $\mathcal{L}^\dagger$ of a GKSL generator on $M_d(\mathbb{C})$ satisfies $\mathcal{L}^\dagger(A) = i[H, A] + \sum_k \gamma_k (L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\})$, is unital ($\mathcal{L}^\dagger(I) = 0$), and obeys the Lindblad dissipation inequality $\mathcal{L}^\dagger(A^\dagger A) \ge \mathcal{L}^\dagger(A^\dagger)A + A^\dagger \mathcal{L}^\dagger(A)$.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k (L_k \rho L_k^\dagger - \frac{1}{2}\{L_k^\dagger L_k, \rho\})$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k \ge 0$.

**(1) Explicit dual form and unitality.** The adjoint superoperator $\mathcal{L}^\dagger : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ characterized by $\operatorname{Tr}(\mathcal{L}(\rho)\, A) = \operatorname{Tr}(\rho\, \mathcal{L}^\dagger(A))$ for all $\rho, A \in M_d(\mathbb{C})$ is given by

$$
\mathcal{L}^\dagger(A) = i[H, A] + \sum_{k=1}^{m} \gamma_k \left(L_k^\dagger A L_k - \frac{1}{2}\{L_k^\dagger L_k, A\}\right).
$$

It satisfies $\mathcal{L}^\dagger(I) = 0$ (equivalently $\mathcal{E}_t^\dagger(I) = I$ for all $t \ge 0$, corresponding to Schrödinger trace preservation) and $\mathcal{L}^\dagger(A^\dagger) = \mathcal{L}^\dagger(A)^\dagger$.

**(2) Dissipation (infinitesimal Kadison–Schwarz) inequality.** For every $A \in M_d(\mathbb{C})$, the *dissipation function* $\Gamma(A, B) := \mathcal{L}^\dagger(A^\dagger B) - \mathcal{L}^\dagger(A^\dagger) B - A^\dagger \mathcal{L}^\dagger(B)$ equals

$$
\Gamma(A, A) = \mathcal{L}^\dagger(A^\dagger A) - \mathcal{L}^\dagger(A^\dagger) A - A^\dagger \mathcal{L}^\dagger(A) = \sum_{k=1}^{m} \gamma_k\, [L_k, A]^\dagger [L_k, A] \ge 0.
$$

In particular, $\Gamma(A, A) = 0$ if and only if $[L_k, A] = 0$ for every index $k$ with $\gamma_k > 0$.

**(3) Conserved observables.** An observable $J \in M_d(\mathbb{C})$ is a *conserved quantity* ($\operatorname{Tr}(J \mathcal{E}_t(\rho)) = \operatorname{Tr}(J \rho)$ for all $\rho$ and all $t \ge 0$) if and only if $\mathcal{L}^\dagger(J) = 0$.

## Proof sketch

Applying cyclicity of the trace to $\operatorname{Tr}(-i[H, \rho] A) = \operatorname{Tr}(\rho\, i[H, A])$ and $\operatorname{Tr}(L_k \rho L_k^\dagger A) = \operatorname{Tr}(\rho\, L_k^\dagger A L_k)$ gives the formula for $\mathcal{L}^\dagger$, from which $\mathcal{L}^\dagger(I) = 0$ is immediate. For the dissipation identity, the Hamiltonian commutator $i[H, \cdot]$ is a $*$-derivation and cancels identically from $\Gamma(A, A)$, while each dissipator term simplifies directly to

$$
L_k^\dagger A^\dagger A L_k - L_k^\dagger A^\dagger L_k A - A^\dagger L_k^\dagger A L_k + A^\dagger L_k^\dagger L_k A = [L_k, A]^\dagger [L_k, A] \ge 0,
$$

because the anticommutator cross terms $-\frac{1}{2} L_k^\dagger L_k A^\dagger A$ and $-\frac{1}{2} A^\dagger A L_k^\dagger L_k$ cancel against those in $\mathcal{L}^\dagger(A^\dagger)A + A^\dagger\mathcal{L}^\dagger(A)$.

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)

## Sources

- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48 (1976), 119–130, Lemma 1 and Section 3. [https://doi.org/10.1007/BF01608499](https://doi.org/10.1007/BF01608499)
- D. E. Evans, *Irreducible quantum dynamical semigroups*, Commun. Math. Phys. 54 (1977), 293–297, Section 3. [https://doi.org/10.1007/BF01614091](https://doi.org/10.1007/BF01614091)
- A. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012, Section 3.2.2. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8)
