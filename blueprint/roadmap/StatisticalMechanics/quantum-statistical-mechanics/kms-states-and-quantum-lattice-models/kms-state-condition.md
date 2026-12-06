# Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system

A state $\omega$ on a $C^*$-dynamical system $(\mathcal{A}, \tau)$ is a $(\tau, \beta)$-KMS state if every correlation function $t \mapsto \omega(A\tau_t(B))$ extends holomorphically across the strip of width $\beta$ to $\omega(\tau_t(B)A)$.

Let $(\mathcal{A}, \tau)$ be a unital $C^*$-dynamical system and fix an inverse temperature $\beta \in \mathbb{R} \setminus \{0\}$. Denote by $\mathcal{D}_\beta$ the open horizontal strip $0 < \operatorname{Im} z < \beta$ in $\mathbb{C}$ when $\beta > 0$ (and $\beta < \operatorname{Im} z < 0$ when $\beta < 0$), with closure $\overline{\mathcal{D}_\beta}$.

**Definition (Kubo, 1957; Martin–Schwinger, 1959; Haag–Hugenholtz–Winnink, 1967).** A state $\omega$ on $\mathcal{A}$ is a *$(\tau, \beta)$-KMS state* if for every pair $A, B \in \mathcal{A}$ there exists a complex function $F_{A,B} : \overline{\mathcal{D}_\beta} \to \mathbb{C}$ that is bounded and continuous on $\overline{\mathcal{D}_\beta}$, holomorphic on $\mathcal{D}_\beta$, and satisfies the boundary conditions

$$
F_{A,B}(t) = \omega\big(A\, \tau_t(B)\big),
\qquad
F_{A,B}(t + i\beta) = \omega\big(\tau_t(B)\, A\big)
\qquad \text{for all } t \in \mathbb{R}.
$$

Equivalently (Bratteli–Robinson Proposition 5.3.7), $\omega$ is $(\tau, \beta)$-KMS if and only if for every $A \in \mathcal{A}$ and every entire $\tau$-analytic element $B \in \mathcal{A}_\tau$,

$$
\omega\big(A\, \tau_{i\beta}(B)\big) = \omega(B A).
$$

At $\beta = 0$, a $(\tau, 0)$-KMS state is defined to be a $\tau$-invariant tracial state ($\omega(AB) = \omega(BA)$). The KMS condition provides the intrinsic algebraic characterization of thermal equilibrium in infinite-volume quantum systems where the density operator $e^{-\beta H} / \operatorname{tr}(e^{-\beta H})$ no longer exists.

## Depends on

- [C*-dynamical system and analytic elements](cstar-dynamical-system.md): $C^*$-dynamical system $(\mathcal{A}, \tau)$ and analytic subalgebra $\mathcal{A}_\tau$

## Proof depends on

- [C*-dynamical system and analytic elements](cstar-dynamical-system.md): norm density of the entire $\tau$-analytic subalgebra $\mathcal{A}_\tau$

## Sources

- R. Haag, N. M. Hugenholtz, and M. Winnink, "On the equilibrium states in quantum statistical mechanics", *Communications in Mathematical Physics* 5 (1967), 215–236, §III, eqs. (3.26)–(3.32), and §IV, [doi:10.1007/BF01646342](https://doi.org/10.1007/BF01646342).
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, Definition 5.3.1 and Proposition 5.3.7, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
