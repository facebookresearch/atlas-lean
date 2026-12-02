# Symplectic product of Pauli operators

For $n \in \mathbb{N}$, the symplectic product is the bilinear form over $\mathbb{F}_2$ on
$\mathbb{F}_2^n \times \mathbb{F}_2^n$ given by

$$\omega\big((a, b), (a', b')\big) = a \cdot b' + a' \cdot b \in \mathbb{F}_2, \qquad u \cdot v = \sum_{i=1}^n u_i v_i \bmod 2.$$

## Remarks

The pair $(a, b)$ records the [Pauli operator](../css-codes/pauli.md) $X^a Z^b$, which acts by $X$ on the qubits in the
support of $a$ and by $Z$ on those in the support of $b$. It is the binary vector of each element $i^k X^a Z^b$ of the
[Pauli group](pauli-group-on-n-qubits.md), whatever its phase; writing the $Z$ part first,
$Z^b X^a = (-1)^{a \cdot b} X^a Z^b$ differs from $X^a Z^b$ only by a phase, so it has the same binary vector.

## Sources

- J. Preskill, *Lecture Notes for Physics 229: Quantum Information and Computation*, Chapter 7 "Quantum Error Correction" (Caltech, 1998; https://www.preskill.caltech.edu/ph229/notes/chap7.pdf), Section 7.9.2, equations (7.126)–(7.130).
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.4, equation (3.23).
- A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via codes over GF(4)*, IEEE Trans. Inform. Theory 44 (1998), 1369–1387, arXiv:quant-ph/9608006, Section 2, equation (1).
