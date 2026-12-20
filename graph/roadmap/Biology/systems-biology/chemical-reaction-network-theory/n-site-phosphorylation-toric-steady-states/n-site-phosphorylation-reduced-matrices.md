# Reduced matrices for the n-site phosphorylation system

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive reaction-rate vector $\kappa$, and its [complex-to-species rate matrix](n-site-phosphorylation-sigma-matrix.md) $\Sigma_n$.

The matrix $\Sigma'_n\in\mathbb{R}^{3n\times4n}$ is obtained from $\Sigma_n$ by deleting its first row, its last two rows, and its columns $n+1$ and $2n+2$. Retain the original labels for the remaining columns: for

$$
j\in\lbrace1,\dots,4n+2\rbrace\setminus\lbrace n+1,2n+2\rbrace,
$$

$C(j)\in\mathbb{R}^{3n}$ is the column of $\Sigma'_n$ corresponding to column $j$ of $\Sigma_n$.

Define the square matrix $\Sigma''_n\in\mathbb{R}^{3n\times3n}$ by

$$
\Sigma''_n=
[C(1)|\cdots|C(n)|C(n+2)|\cdots|C(2n+1)|
C(2n+3)|\cdots|C(3n+2)].
$$

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)
- [Complex-to-species rate matrix of the n-site phosphorylation system](n-site-phosphorylation-sigma-matrix.md)

## Proof depends on

None.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Section 4.2, definitions of $\Sigma'_n$, $C(j)$ and $\Sigma''_n$. <https://doi.org/10.1007/s11538-011-9685-x>
