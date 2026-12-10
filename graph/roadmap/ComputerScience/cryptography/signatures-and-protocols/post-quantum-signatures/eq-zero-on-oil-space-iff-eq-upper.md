# The UOV 3.0 matrix $P^{(3)}$

Let $F$ be a field, $O \in F^{v \times o}$,
$P^{(1)} \in F^{v \times v}$ and $P^{(2)} \in F^{v \times o}$, and let $P^{(3)} \in F^{o \times o}$
be upper-triangular. Then the quadratic polynomial
$p(x) = x^T \begin{pmatrix} P^{(1)} & P^{(2)} \\ 0 & P^{(3)} \end{pmatrix} x$ vanishes on the
column space of $\binom{O}{I_o}$ if and only if
$P^{(3)} = \mathrm{Upper}(-O^T P^{(1)} O - O^T P^{(2)})$, where for $M \in F^{o \times o}$,
$\mathrm{Upper}(M)$ is the upper-triangular matrix with $\mathrm{Upper}(M)_{ii} = M_{ii}$ and
$\mathrm{Upper}(M)_{ij} = M_{ij} + M_{ji}$ for $i < j$.

## Sources

- W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 12, which states that $p$ vanishes on the oil space if and only if $O^T P^{(1)} O + O^T P^{(2)} + P^{(3)}$ is alternating, sets $P^{(3)} := \mathrm{Upper}(-O^T P^{(1)} O - O^T P^{(2)})$, and defines $\mathrm{Upper}(M)$ as the unique upper-triangular $M'$ with $M' - M$ alternating, over $\mathbb{F}_q$, for upper-triangular $P^{(1)}$ and $P^{(3)}$.
