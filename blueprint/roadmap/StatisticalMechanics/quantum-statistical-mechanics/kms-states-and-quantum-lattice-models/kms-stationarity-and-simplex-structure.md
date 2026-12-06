# Stationarity and Choquet simplex structure of KMS states

Every $(\tau, \beta)$-KMS state is automatically time-invariant, and the set $K_\beta(\tau)$ of all $(\tau, \beta)$-KMS states is a weak*-compact convex Choquet simplex whose extreme points are the factor KMS states.

Let $(\mathcal{A}, \tau)$ be a unital $C^*$-dynamical system and fix $\beta \in \mathbb{R} \setminus \{0\}$. Let $K_\beta(\tau)$ denote the set of all $(\tau, \beta)$-KMS states on $\mathcal{A}$, equipped with the weak* topology on the dual $\mathcal{A}^*$.

**Theorem (Bratteli–Robinson).**

1. (Automatic stationarity.) Every $\omega \in K_\beta(\tau)$ is $\tau$-invariant:

$$
\omega\big(\tau_t(A)\big) = \omega(A) \qquad \text{for all } A \in \mathcal{A} \text{ and } t \in \mathbb{R}.
$$

(Proof sketch: setting $A = 1$ in the KMS condition gives $F_{1,B}(t + i\beta) = F_{1,B}(t)$, so $F_{1,B}$ extends by $\beta$-periodicity to a bounded entire function on $\mathbb{C}$, which is constant by Liouville's theorem.)

2. (Compactness, convexity, and Choquet simplex.) The set $K_\beta(\tau)$ is a weak*-compact convex subset of the state space $E_{\mathcal{A}}$ and forms a Choquet simplex: when $\mathcal{A}$ is separable, every $\omega \in K_\beta(\tau)$ admits a unique central disintegration into extreme points of $K_\beta(\tau)$.

3. (Extreme KMS states are factors.) A state $\omega \in K_\beta(\tau)$ is an extreme point of $K_\beta(\tau)$ if and only if its GNS von Neumann algebra $\mathcal{M} = \pi_\omega(\mathcal{A})''$ is a factor (has trivial center $\mathcal{M} \cap \mathcal{M}' = \mathbb{C} I$). Non-uniqueness $|K_\beta(\tau)| > 1$ therefore expresses phase coexistence, with extremal (factor) KMS states playing the role of pure thermodynamic phases.

## Depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): $(\tau, \beta)$-KMS condition
- [Existence of a unit cyclic vector in the GNS space](../../../Analysis/operator-algebras/gns-construction/exists-gns-cyclic-vector.md): GNS Hilbert space and representation $\pi_\omega$ of a $C^*$-algebra state

## Proof depends on

- [Kubo–Martin–Schwinger (KMS) state on a C*-dynamical system](kms-state-condition.md): boundary condition at $A = 1$ and Liouville's theorem
- [Existence of a unit cyclic vector in the GNS space](../../../Analysis/operator-algebras/gns-construction/exists-gns-cyclic-vector.md): GNS cyclic representation $\pi_\omega$ and its bicommutant $\pi_\omega(\mathcal{A})''$

## Sources

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, Proposition 5.3.3 and Theorem 5.3.30, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
- R. Haag, *Local Quantum Physics*, 2nd ed., Springer, 1996, Chapter V, §V.1.4, [doi:10.1007/978-3-642-61458-3](https://doi.org/10.1007/978-3-642-61458-3).
