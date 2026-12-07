# The Laplace mechanism is differentially private

This page concerns the Laplace mechanism, which releases a vector-valued query on a database with added Laplace noise scaled to the query's sensitivity. It asks whether this noisy release protects each individual in the database in the sense of differential privacy.

**Differential privacy.** Two genotype databases are neighbours if they differ in one individual. A randomized function $F$ is $\epsilon$-differentially private if for all neighbouring $D, D'$ and all measurable sets $S$,

$$\Pr(F(D) \in S) \le e^{\epsilon} \Pr(F(D') \in S).$$

**Sensitivity and Laplace noise.** For a query $f$ with values in $\mathbb{R}^k$, $\Delta f = \max_{D, D' \text{ neighbors}} \lVert f(D) - f(D') \rVert_1$ is the $\ell_1$ sensitivity, and $\mathrm{Lap}_k(\lambda)$ is the random vector in $\mathbb{R}^k$ with density proportional to $e^{-\lVert x \rVert_1/\lambda}$.

**Theorem.** Let $\epsilon > 0$ and let $f$ take values in $\mathbb{R}^k$. The Laplace mechanism releases $f(D) + \mathrm{Lap}_k(\Delta f/\epsilon)$; it is $\epsilon$-differentially private.

## Depends on

- [Differential privacy](../../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md)

## Proof depends on

None.

## Sources

- S. Simmons, B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016) 1293-1300, Section 3.1, Theorem 1,
  <https://doi.org/10.1093/bioinformatics/btw009> (PMC4848404).
