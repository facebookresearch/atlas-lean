# Non-identifiable rates of 4×4 CS Markov matrices

This page concerns rate identifiability in the strand-symmetric model. It asks whether an embeddable $4\times4$ centrosymmetric Markov matrix determines its Markov generator (its substitution rates) uniquely, and how large the set of exceptions can be.

**Setting.** A *Markov matrix* is a nonnegative real square matrix with unit row sums. A *rate matrix* has zero row sums and nonnegative off-diagonal entries. A Markov matrix $M$ is *embeddable* if $M=\exp(Q)$ for some rate matrix $Q$ (a *Markov generator*). The rates of an embeddable $M$ are *identifiable* if its Markov generator is unique. A real $n\times n$ matrix $A=(a_{ij})$ is *centrosymmetric* (CS) if $a_{ij}=a_{n+1-i,\,n+1-j}$. For nucleotides ordered $A,C,G,T$, $4\times4$ CS Markov matrices are exactly the transition matrices of the **strand-symmetric model**:

$$M=\begin{pmatrix}m_{11}&m_{12}&m_{13}&m_{14}\\ m_{21}&m_{22}&m_{23}&m_{24}\\ m_{24}&m_{23}&m_{22}&m_{21}\\ m_{14}&m_{13}&m_{12}&m_{11}\end{pmatrix}.$$

Such an $M$ is determined by the six entries $m_{12},m_{13},m_{14},m_{21},m_{23},m_{24}$, because the rows sum to one. So the set of $4\times4$ CS Markov matrices is a subset of $\mathbb{R}^6$, and *positive-measure* means positive Lebesgue measure in $\mathbb{R}^6$ in these coordinates.

**Proposition.** For $4\times4$ CS Markov matrices, there is a positive-measure set of embeddable $4\times4$ CS Markov matrices whose Markov generator is **not** unique (rates not identifiable), all of whose generators are CS.

## Depends on

None.

## Proof depends on

- [Logarithm enumeration for 4×4 CS Markov matrices](logarithm-enumeration-for-4-4-cs-markov-matrices.md)

## Expansion

Non-identifiability comes from complex eigenvalue pairs, where two different branches $k$ can both give rate matrices on an open set.

## Sources

- Muhammad Ardiyansyah, Dimitra Kosta and Jordi Roca-Lacostena, "Embeddability of centrosymmetric matrices capturing the double-helix structure in natural and synthetic DNA", Journal of Mathematical Biology 86 (2023), 69, <https://doi.org/10.1007/s00285-023-01895-8>; numbering as in arXiv:2202.05889: Proposition 3.9.
