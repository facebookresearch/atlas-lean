# Stationary states, Frigerio fixed-point algebra, and Evans irreducibility

Every finite-dimensional quantum dynamical semigroup admits a stationary state; it is irreducible (with a unique, faithful stationary state) if and only if no proper nonzero subspace is invariant under $H_{\mathrm{eff}}$ and all $L_k$, and when a faithful stationary state exists, $\ker(\mathcal{L}^\dagger) = \{H, L_k, L_k^\dagger\}'$.

Let $\mathcal{L}(\rho) = -i[H, \rho] + \sum_{k=1}^{m} \gamma_k \mathcal{D}[L_k](\rho)$ be a GKSL generator on $M_d(\mathbb{C})$ ($1 \le d < \infty$) with $H = H^\dagger$ and $\gamma_k > 0$, and define the effective non-Hermitian Hamiltonian

$$
H_{\mathrm{eff}} = H - \frac{i}{2}\sum_{k=1}^{m} \gamma_k L_k^\dagger L_k.
$$

**(1) Existence of stationary states.** The compact convex set of density matrices $\mathcal{S}(\mathbb{C}^d) = \{\rho \in M_d(\mathbb{C}) : \rho \ge 0,\, \operatorname{Tr}\rho = 1\}$ contains at least one stationary state $\rho_\infty$ satisfying $\mathcal{L}(\rho_\infty) = 0$ (equivalently $\mathcal{E}_t(\rho_\infty) = \rho_\infty$ for all $t \ge 0$).

**(2) Frigerio's fixed-point algebra theorem under faithfulness.** (Frigerio 1978, Theorem 3.1) Suppose $(\mathcal{E}_t)_{t \ge 0}$ admits a *faithful* (strictly positive definite, $\rho_\infty > 0$) stationary state. Then the Heisenberg fixed-point space $\ker(\mathcal{L}^\dagger) = \{A \in M_d(\mathbb{C}) : \mathcal{L}^\dagger(A) = 0\}$ is a unital $*$-subalgebra of $M_d(\mathbb{C})$ equal to the commutant

$$
\ker(\mathcal{L}^\dagger) = \{H, L_1, \dots, L_m, L_1^\dagger, \dots, L_m^\dagger\}'.
$$

In particular, when a faithful stationary state exists, it is unique if and only if $\{H, L_k, L_k^\dagger\}' = \mathbb{C} I$.

**(3) Evans' irreducibility criterion.** (Evans 1977, Theorem 2.1) The semigroup $(\mathcal{E}_t)_{t \ge 0}$ is *irreducible*—meaning no nontrivial orthogonal projection $P \notin \{0, I\}$ satisfies $\mathcal{E}_t(P M_d(\mathbb{C}) P) \subseteq P M_d(\mathbb{C}) P$ for all $t \ge 0$—if and only if no proper nonzero subspace $V \subsetneq \mathbb{C}^d$ is invariant under $H_{\mathrm{eff}}$ and every $L_k$ ($1 \le k \le m$). Every irreducible finite-dimensional quantum dynamical semigroup has a unique stationary state, and that state is strictly positive. (Without faithfulness in (2), $\{H, L_k, L_k^\dagger\}' = \mathbb{C}I$ alone does not ensure faithfulness: for $d = 2$, $H = 0$, $L_1 = |0\rangle\langle 1|$, the commutant is $\mathbb{C}I$, yet $\operatorname{span}\{|0\rangle\}$ is invariant under $H_{\mathrm{eff}}$ and $L_1$, and the unique stationary state $|0\rangle\langle 0|$ has rank $1$.)

## Proof sketch

Existence in (1) follows from the Schauder–Tychonoff or Markov–Kakutani fixed-point theorem applied to the commuting family $\{\mathcal{E}_t\}_{t \ge 0}$ on the compact convex set $\mathcal{S}(\mathbb{C}^d)$.

For (2), if $A \in \ker(\mathcal{L}^\dagger)$ and $\rho_\infty > 0$ satisfies $\mathcal{L}(\rho_\infty) = 0$, then by the dissipation identity

$$
0 = \operatorname{Tr}\bigl(\mathcal{L}(\rho_\infty)\, A^\dagger A\bigr) = \operatorname{Tr}\bigl(\rho_\infty\, \mathcal{L}^\dagger(A^\dagger A)\bigr) = \sum_{k=1}^{m} \gamma_k \operatorname{Tr}\bigl(\rho_\infty [L_k, A]^\dagger [L_k, A]\bigr).
$$

Because $\rho_\infty > 0$ and $\gamma_k > 0$, each term vanishes, forcing $[L_k, A] = 0$; applying the same argument to $A^\dagger \in \ker(\mathcal{L}^\dagger)$ gives $[L_k^\dagger, A] = 0$, and then $0 = \mathcal{L}^\dagger(A) = i[H, A]$ gives $[H, A] = 0$. Conversely, any $A$ in the commutant satisfies $\mathcal{L}^\dagger(A) = 0$.

For (3), a projection $P$ defines an invariant face iff $\mathcal{E}_t(P X P) = P \mathcal{E}_t(P X P) P$ for all $X \in M_d(\mathbb{C})$ and $t \ge 0$, equivalently iff both $(I - P)\mathcal{L}(P X P)(I - P) = 0$ and $(I - P)\mathcal{L}(P X P)P = 0$ for all $X$. Taking $X = P$ in the first block gives $\sum_k \gamma_k (I - P) L_k P L_k^\dagger (I - P) = 0$, forcing $(I - P) L_k P = 0$ for every $k$; substituting $(I - P) L_k P = 0$ into the off-diagonal block $(I - P)\mathcal{L}(P X P)P = -i(I - P) H_{\mathrm{eff}} P X P = 0$ for all $X$ forces $(I - P) H_{\mathrm{eff}} P = 0$, i.e., invariance of $\operatorname{ran}(P)$ under $H_{\mathrm{eff}}$ and every $L_k$.

## Depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and dissipation inequality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Proof depends on

- [Gorini–Kossakowski–Sudarshan–Lindblad (GKSL) generator theorem](gksl-lindblad-generator-theorem.md)
- [Heisenberg adjoint Lindbladian and dissipation inequality](heisenberg-adjoint-lindbladian-and-unitality.md)

## Sources

- D. E. Evans, *Irreducible quantum dynamical semigroups*, Commun. Math. Phys. 54 (1977), 293–297, Theorem 2.1. [https://doi.org/10.1007/BF01614091](https://doi.org/10.1007/BF01614091)
- A. Frigerio, *Stationary states of quantum dynamical semigroups*, Commun. Math. Phys. 63 (1978), 269–276, Theorem 3.1. [https://doi.org/10.1007/BF01196936](https://doi.org/10.1007/BF01196936)
- A. Rivas and S. F. Huelga, *Open Quantum Systems: An Introduction*, Springer, 2012, Section 3.3. [https://doi.org/10.1007/978-3-642-23354-8](https://doi.org/10.1007/978-3-642-23354-8)
