# Stationarity of KMS states

Every $(\tau, \beta)$-KMS state is automatically time-invariant.

Let $(\mathcal{A}, \tau)$ be a unital $C^*$-dynamical system and fix $\beta \in \mathbb{R} \setminus \{0\}$. Let $K_\beta(\tau)$ denote the set of all $(\tau, \beta)$-KMS states on $\mathcal{A}$, equipped with the weak* topology on the dual $\mathcal{A}^*$.

**Theorem (Bratteli–Robinson).** Every $\omega \in K_\beta(\tau)$ is $\tau$-invariant:

$$
\omega\big(\tau_t(A)\big) = \omega(A) \qquad \text{for all } A \in \mathcal{A} \text{ and } t \in \mathbb{R}.
$$

(Proof sketch: setting $A = 1$ in the KMS condition gives $F_{1,B}(t + i\beta) = F_{1,B}(t)$, so $F_{1,B}$ extends by $\beta$-periodicity to a bounded entire function on $\mathbb{C}$, which is constant by Liouville's theorem.)

## Depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): $(\tau, \beta)$-KMS condition

## Proof depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): boundary condition at $A = 1$ and Liouville's theorem

## Sources

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.3.1 (The KMS Condition), [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
- R. Haag, *Local Quantum Physics*, 2nd ed., Springer, 1996, Chapter V, §V.1.4, [doi:10.1007/978-3-642-61458-3](https://doi.org/10.1007/978-3-642-61458-3).
