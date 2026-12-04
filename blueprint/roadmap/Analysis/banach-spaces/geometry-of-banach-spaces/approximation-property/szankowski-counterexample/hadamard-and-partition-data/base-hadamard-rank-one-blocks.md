# Rank-one blocks and orthogonal ranges of the base Hadamard

For \(S_i=\{i\}\times[m]\) and \(J_j=\{j\}\times[m]\), the block \(P_{S_i}WP_{J_j}\) has rank one and both norms equal to \(m=\sqrt q\). For fixed \(i\), its ranges for distinct \(j\) are orthogonal.

## Proof sketch

The block is the outer product of column \(j\) of \(A\) and row \(i\) of \(A\), each of norm \(\sqrt m\). Its single presentation has cost \(m\). On the unit vector obtained by dividing the row vector by \(\sqrt m\), its image has norm \(m\); Cauchy–Schwarz bounds the operator norm above by \(m\), and bounds every nuclear presentation below by \(m\). Orthogonality of distinct columns gives the range assertion.

## Depends on

- [The symmetric base Hadamard tensor](base-hadamard-tensor.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Property(5.5) and facts(5.8)–(5.11), printed pp106–107.
