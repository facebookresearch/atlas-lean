# For a self-adjoint operator on a separable Hilbert space and a compact operator $K$, the Heisenberg conjugate $U(t)^*KU(t)$ depends continuously on $t$ in operator norm

Let $A$ be a self-adjoint operator, possibly unbounded, on a separable complex Hilbert space $H$, with inner product linear in the second entry. Let $P_A$ be its projection-valued measure, $U(t)=e^{-itA}$ for real $t$, and, for $u\in H$, $\mu_u(B)=\|P_A(B)u\|^2$ the scalar spectral measure of $u$ on Borel $B\subseteq\mathbb R$. For an eigenvalue $\lambda$ of $A$ write $P_\lambda=P_A(\{\lambda\})$. Let $K$ be a compact operator on $H$.

**Lemma.** The map $t\mapsto U(t)^*KU(t)$ from $\mathbb R$ to the bounded operators on $H$ is continuous for the operator norm, and $\|U(t)^*KU(t)\|=\|K\|$ for every $t$.

## Depends on

- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md), for the unitary group $U(t)$.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md), for strong continuity of the unitary group.
- [Compact right composition upgrades strong convergence](strong-convergence-after-a-compact-factor/compact-right-composition-upgrades-strong-convergence.md), along sequences $s_n\to t$, for norm convergence after a compact right factor.
- [Schauder's theorem](../schauder-s-theorem-on-compact-adjoints/is-compact-operator-adjoint.md), for compactness of the adjoint.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for isometricity of the adjoint.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
