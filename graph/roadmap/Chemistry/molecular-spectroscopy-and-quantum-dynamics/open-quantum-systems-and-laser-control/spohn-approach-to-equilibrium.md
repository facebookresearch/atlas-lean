# Spohn Approach-to-Equilibrium Theorem for Open N-Level Systems

If the jump operators of an $N$-level GKSL generator span an adjoint-closed set whose commutant is trivial, the dynamics has a unique stationary state, that state is faithful, and every initial density matrix converges to it.

Fix $\hbar=1$ and $N\ge 1$. Let $\mathcal L(\rho)=-i[H,\rho]+\sum_{k=1}^{m}\big(L_k\rho L_k^{\dagger}-\frac12\{L_k^{\dagger}L_k,\rho\}\big)$ act on $N\times N$ complex matrices, with $H=H^{\dagger}$ and $L_1,\dots,L_m$ arbitrary matrices. A state is a density matrix $\rho\ge 0$ with $\operatorname{tr}\rho=1$; it is stationary if $\mathcal L(\rho)=0$ and faithful if $\rho>0$. Write $\{L_k\}'$ for the set of matrices $X$ with $XL_k=L_kX$ for all $k$.

**Theorem.** Assume (a) the linear span of $\{L_1,\dots,L_m\}$ is closed under the adjoint, and (b) $\{L_k\}'=\mathbb C\mathbf 1$. Then $\mathcal L$ has exactly one stationary state $\rho_\infty$, $\rho_\infty$ is faithful, and for every state $\rho$,

$$
\lim_{t\to\infty}e^{t\mathcal L}\rho=\rho_\infty .
$$

Equivalently, $0$ is a simple eigenvalue of $\mathcal L$ and every other eigenvalue has strictly negative real part.

**Corollary (thermalization).** Let $K$ be the secular weak-coupling generator for a thermal reservoir at inverse temperature $\beta>0$, with jump structure $\sum_{\omega}\sum_{\alpha,\nu}\gamma_{\alpha\nu}(\omega)A_\nu(\omega)\rho A_\alpha(\omega)^{\dagger}$, where $\omega$ ranges over the Bohr frequencies of $H_S$. If the coefficient matrix $(\gamma_{\alpha\nu}(\omega))_{\alpha\nu}$ is positive definite for every Bohr frequency $\omega$ and the only matrices commuting with every $A_\alpha(\omega)$ are scalars, then $e^{\tau K}\rho\to e^{-\beta H_S}/\operatorname{tr}e^{-\beta H_S}$ as $\tau\to\infty$ for every state $\rho$.

## Context

The theorem gives a checkable algebraic criterion for irreversible relaxation of a molecule to a unique equilibrium, and its corollary turns the weak-coupling generator into a proof that a molecule weakly coupled to a thermal solvent relaxes to the Boltzmann distribution.

## Depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)
- [Davies Weak-Coupling Limit Theorem](davies-weak-coupling-limit.md)

## Proof depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)
- [Davies Weak-Coupling Limit Theorem](davies-weak-coupling-limit.md)

## Expansion

Existence of a stationary state follows from compactness and convexity of the state space and the Markov-Kakutani fixed-point theorem. If $P$ is the support projection of a stationary state, invariance of its support gives $(\mathbf 1-P)L_kP=0$ for all $k$; by (a) also $(\mathbf 1-P)L_k^{\dagger}P=0$, so $P\in\{L_k\}'$ and $P=\mathbf 1$ by (b), hence every stationary state is faithful; two distinct ones would produce, by subtracting a maximal multiple, a non-faithful stationary state. For relaxation, if $\mathcal L^{*}(X)=i\theta X$ with $\theta\in\mathbb R$, the dissipation identity $\mathcal L^{*}(X^{\dagger}X)-X^{\dagger}\mathcal L^{*}(X)-\mathcal L^{*}(X^{\dagger})X=\sum_k[L_k,X]^{\dagger}[L_k,X]$ evaluated in the faithful state gives $[L_k,X]=0$, so $X$ is scalar and $\theta=0$; boundedness of the CP TP semigroup makes the eigenvalue $0$ semisimple. The corollary uses that the jump span equals the span of the $A_\alpha(\omega)$, which is adjoint closed since $A_\alpha(\omega)^{\dagger}=A_\alpha(-\omega)$, and that the Gibbs state is stationary by detailed balance. Prerequisites are the support-invariance lemma for GKSL generators, the dissipation identity, and spectral theory of uniformly bounded matrix semigroups.

## Sources

- [H. Spohn, An algebraic condition for the approach to equilibrium of an open N-level system, Lett. Math. Phys. 2, 33-38 (1977)](https://doi.org/10.1007/BF00420668)
