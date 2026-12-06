# Girko's Hermitization identity

The logarithmic potential of the empirical eigenvalue measure of a square complex matrix $A$ is determined by the empirical singular-value measures of the shifted matrices $A - zI$.

For any $N \times N$ complex matrix $A$ with empirical eigenvalue measure $\mu_A = N^{-1} \sum_{j=1}^N \delta_{\lambda_j(A)}$ and empirical singular-value measure $\nu_{A - zI} = N^{-1} \sum_{j=1}^N \delta_{s_j(A - zI)}$, for every $z \in \mathbb{C}$ not in the spectrum of $A$,

$$
U_{\mu_A}(z) = -\frac{1}{N} \log |\det(A - zI)| = -\int_0^\infty \log x\, d\nu_{A - zI}(x).
$$

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Logarithmic potential of a planar probability measure](logarithmic-potential-and-girko-hermitization.md)

## Expansion

The identity reduces the convergence of non-Hermitian spectral measures to the convergence of the Hermitian matrices $(A - zI)(A - zI)^*$, together with uniform integrability of $\log x$ near $x = 0$ (Bordenave and Chafaï, Lemma 4.3).

## Sources

- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.8, Lemma 2.8.1.
- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [Project Euclid](https://doi.org/10.1214/11-PS183), Section 4.1, Equation (4.7), and Lemma 4.3.
