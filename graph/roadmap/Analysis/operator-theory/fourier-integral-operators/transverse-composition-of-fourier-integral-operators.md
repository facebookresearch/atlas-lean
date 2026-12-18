# Transverse composition calculus for Fourier integral operators

If two homogeneous canonical relations $C_1 \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ and $C_2 \subseteq (T^*Y \setminus 0) \times (T^*Z \setminus 0)$ compose transversely with proper injective projection, then the operator composition of $A_1 \in I^{m_1}(X, Y; C_1)$ and $A_2 \in I^{m_2}(Y, Z; C_2)$ is a Fourier integral operator of order $m_1 + m_2$ associated to $C_1 \circ C_2$.

**Theorem (Hörmander).** Let $A_1 \in I^{m_1}(X, Y; C_1)$ and $A_2 \in I^{m_2}(Y, Z; C_2)$, with at least one of $A_1, A_2$ properly supported so that $A_1 \circ A_2 \colon C_c^\infty(Z) \to \mathcal{D}'(X)$ is well-defined. Assume:

1. **Transversality:** the product $C_1 \times C_2$ intersects $T^*X \times \Delta(T^*Y) \times T^*Z$ transversely in $T^*X \times T^*Y \times T^*Y \times T^*Z$; and
2. **Embedded proper composition:** the projection of $(C_1 \times C_2) \cap (T^*X \times \Delta(T^*Y) \times T^*Z)$ onto $(T^*X \setminus 0) \times (T^*Z \setminus 0)$ is proper and injective (so its image $C_1 \circ C_2$ is a closed embedded homogeneous canonical relation).

Then

$$
A_1 \circ A_2 \in I^{m_1 + m_2}(X, Z; C_1 \circ C_2).
$$

In particular, composing a pseudodifferential operator $P \in \Psi^{m_1}_{1,0}(X)$ with $A \in I^{m_2}(X, Y; C)$ (where $C_1 = \Delta(T^*X \setminus 0)$ always intersects transversely) yields $PA \in I^{m_1 + m_2}(X, Y; C)$.

## Depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)

## Proof depends on

- [Homogeneous canonical relations and Fourier integral operators](canonical-relations-and-fourier-integral-operators.md)
- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 25.2.3, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Theorem 4.2.2, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
