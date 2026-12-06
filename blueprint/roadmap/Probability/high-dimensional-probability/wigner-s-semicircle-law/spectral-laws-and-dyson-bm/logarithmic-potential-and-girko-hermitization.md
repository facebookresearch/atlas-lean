# Logarithmic potential and Girko's Hermitization method

The logarithmic potential $U_\mu(z) = -\int_{\mathbb{C}} \log |z - w|\, d\mu(w)$ recovers a planar measure via $\mu = -\frac{1}{2\pi}\Delta U_\mu$, enabling Girko's Hermitization to express non-Hermitian eigenvalue laws through singular values of $A - zI$.

For a probability measure $\mu$ on $\mathbb{C}$ satisfying $\int_{\mathbb{C}} \log(1 + |w|)\, d\mu(w) < \infty$, its **logarithmic potential** is the locally integrable function $U_\mu : \mathbb{C} \to (-\infty, \infty]$ given by

$$
U_\mu(z) := -\int_{\mathbb{C}} \log |z - w|\, d\mu(w).
$$

In the sense of distributions on $\mathbb{C}$, $\mu = -\frac{1}{2\pi} \Delta U_\mu$. For any $N \times N$ complex matrix $A$ with empirical eigenvalue measure $\mu_A = N^{-1} \sum_{j=1}^N \delta_{\lambda_j(A)}$ and empirical singular-value measure $\nu_{A - zI} = N^{-1} \sum_{j=1}^N \delta_{s_j(A - zI)}$, **Girko's Hermitization identity** states that for every $z \in \mathbb{C}$ not in the spectrum of $A$,

$$
U_{\mu_A}(z) = -\frac{1}{N} \log |\det(A - zI)| = -\int_0^\infty \log x\, d\nu_{A - zI}(x),
$$

linking non-Hermitian spectral convergence to convergence of the Hermitian matrices $(A - zI)(A - zI)^*$ together with uniform integrability of $\log x$ near $x = 0$.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)

## Sources

- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.8, Lemma 2.8.1.
- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, Lemma 4.1 and Lemma 4.3, [Project Euclid](https://doi.org/10.1214/11-PS183).
