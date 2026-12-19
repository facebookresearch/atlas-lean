# The UOV 3.0 oil space is a secret subspace

Let $F$ be a field and
$O \in F^{v \times o}$. The column space of $\binom{O}{I_o}$ is the secret subspace
$T^{-1}(\{x_V = 0\})$ of the invertible matrix
$T = \begin{pmatrix} I_v & -O \\ 0 & I_o \end{pmatrix}$ (`oilTransform O`), and it has
dimension $o$.

## Sources

- derived here. W. Beullens et al., *UOV: Unbalanced Oil and Vinegar, Algorithm Specifications and Supporting Documentation*, Version 3.0, 2026, Section 3.1, p. 12, redefines the trapdoor as $O$, the oil space being the column space of $\binom{O}{I_m}$.
