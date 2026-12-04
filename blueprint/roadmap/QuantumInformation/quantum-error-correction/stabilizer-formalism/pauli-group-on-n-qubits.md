# The Pauli group on $n$ qubits

The $n$-qubit Pauli group $\mathcal{P}_n$ has as elements the triples

$$(k, x, z) \in \mathbb{Z}/4 \times \mathbb{F}_2^n \times \mathbb{F}_2^n ,$$

with the group law given by the product

$$(k, x, z) \cdot (k', x', z') = \big(k + k' + 2\,(z \cdot x'),\ x + x',\ z + z'\big),$$

the identity $(0, 0, 0)$ and the inverse $(k, x, z)^{-1} = \big(-k + 2\,(x \cdot z),\ x,\ z\big)$. Here
$u \cdot v = \sum_j u_j v_j \in \mathbb{F}_2$, and a bit $b \in \mathbb{F}_2$ enters the phase $k \in \mathbb{Z}/4$ as
$2b$, with $b$ read as $0$ or $1$.

## Remarks

The triple $(k, x, z)$ stands for the operator $i^k X^x Z^z$, where $X^x Z^z$ is the
[Pauli operator](../css-codes/pauli.md) that applies phase flips $Z$ on the qubits where $z$ is $1$, then bit flips $X$ on
the qubits where $x$ is $1$. The product above follows the product of these operators: moving $Z^z$ past $X^{x'}$ costs
the sign $(-1)^{z \cdot x'}$. On one qubit, $Y = iXZ$ is $(1, 1, 1)$; de Wolf writes the group as
$\{\pm 1, \pm i\} \cdot \{I, X, Y, Z\}^{\otimes n}$.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 20.1 ("$\mathcal{P}_n = \{+1, -1, +i, -i\} \cdot \{I, X, Y, Z\}^{\otimes n}$ ... which has $4^{n+1}$ elements").
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, California Institute of Technology (1997), arXiv:quant-ph/9705052, Section 3.4 (the binary representation of the Pauli group).
