# Union bound for centered-binomial polynomial noise

Let $k, n \ge 0$ be integers and $\eta$ a positive integer, and let $(X_{i,j})$ be a $k \times n$ array of integer entries each with marginal law $\mathrm{CBD}_\eta$. Reduce each entry modulo $q$ to $x_{i,j}$, with $2\eta < q$; for positive $n$, the rows are the coefficient vectors of an element $\mathbf{x} \in R_q^k$. For every radius $t \ge 0$,

$$
\Pr\bigl[\exists\, i, j:\ |\mathrm{centered}(x_{i,j})| > t\bigr] \;\le\; k n \cdot \Pr_{X \sim \mathrm{CBD}_\eta}\bigl[|X| > t\bigr] \;\le\; 2 k n\, e^{-t^2/\eta},
$$

where $\mathrm{centered}$ takes the representative in $(-q/2, q/2]$. With probability one, every centered lift equals its sampled integer and every centered coefficient has absolute value at most $\eta$.

## Proof sketch

Apply the union bound over the $kn$ coefficients and Hoeffding's inequality to the sum of $2\eta$ independent $\pm\frac12$-centered bits.

## Expansion

Statement prerequisites:

- [The centered binomial distribution](centered-binomial-distribution.md)

## Sources

- Roberto Avanzi et al., "CRYSTALS-Kyber: Algorithm Specifications and Supporting Documentation (version 3.02)", Third-round submission to the NIST post-quantum cryptography standardization process, dated 4 August 2021.
