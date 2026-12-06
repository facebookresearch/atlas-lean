# Cayley transform of a symmetric operator

The Cayley transform $V = (A - i)(A + i)^{-1}$ is a bijection from the symmetric operators on a Hilbert space onto the isometries $V$ with $\operatorname{Ran}(1 - V)$ dense, and $A$ is self-adjoint exactly when $V$ is unitary.

## Statement

Let $\mathfrak{H}$ be a complex Hilbert space. For a symmetric operator $A$ on $\mathfrak{H}$, its **Cayley transform** is

$$
V = (A - i)(A + i)^{-1} : \operatorname{Ran}(A + i) \to \operatorname{Ran}(A - i).
$$

The Cayley transform is a bijection from the set of all symmetric operators $A$ on $\mathfrak{H}$ to the set of all isometric operators $V$ (that is, $\|V\varphi\| = \|\varphi\|$ for all $\varphi \in D(V)$) for which $\operatorname{Ran}(1 - V)$ is dense. Moreover, $A$ is self-adjoint if and only if $V$ is unitary.

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)

## Proof depends on

None.

## Sources

- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 2, §2.6, equation (2.105) and Theorem 2.26, and the sentence after it.
