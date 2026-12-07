# Pauli operators commute exactly when their symplectic product vanishes

For all elements $(k, x, z)$ and $(k', x', z')$ of the $n$-qubit [Pauli group](pauli-group-on-n-qubits.md), the
operators $P = i^k X^x Z^z$ and $Q = i^{k'} X^{x'} Z^{z'}$ satisfy

$$P Q = (-1)^{\omega((x, z), (x', z'))}\, Q P,$$

where $\omega$ is the [symplectic product](symplectic-product-of-pauli-operators.md) of their binary vectors, read as
$0$ or $1$ in the exponent. Moreover, $P$ and $Q$ commute if and only if $\omega((x, z), (x', z')) = 0$, and they
anticommute when it is $1$. So any two elements of the Pauli group commute or anticommute.

Proof: the phases $i^k$ and $i^{k'}$ are scalars, so it suffices to compare the two products of $X^x Z^z$ and
$X^{x'} Z^{z'}$. On a basis state, $X^x Z^z X^{x'} Z^{z'} |v\rangle = (-1)^{z' \cdot v + z \cdot (v + x')} |v + x + x'\rangle$
and $X^{x'} Z^{z'} X^x Z^z |v\rangle = (-1)^{z \cdot v + z' \cdot (v + x)} |v + x + x'\rangle$; the ratio of the two signs
is $(-1)^{x' \cdot z + x \cdot z'}$. Since $X^x Z^z X^{x'} Z^{z'}$ is never $0$, it does not equal its negative, so $P$ and
$Q$ do not commute when $\omega = 1$.

## Informally uses

- [Action of a Pauli operator on a vector](../css-codes/pauli-mul-vec-apply.md)

## Sources

- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Section 7.9.1, property (iv), and Section 7.9.2, equation (7.129).
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.4, equation (3.23).
- D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557, Section 3.1, the paragraph before equation (56).
