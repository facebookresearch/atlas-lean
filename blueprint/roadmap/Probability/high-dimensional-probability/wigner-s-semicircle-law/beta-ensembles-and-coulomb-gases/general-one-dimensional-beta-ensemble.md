# General one-dimensional beta-ensemble with confining potential

For inverse temperature $\beta > 0$ and a lower semicontinuous confining external potential $V : \mathbb{R} \to (-\infty, \infty]$, the one-dimensional $\beta$-ensemble (or log-gas) is the $N$-particle Gibbs probability measure on $\mathbb{R}^N$ with density proportional to $\prod_{i < j} |\lambda_i - \lambda_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_{i=1}^N V(\lambda_i)\bigr)$.

Fix an integer $N \ge 1$, an inverse temperature $\beta > 0$, and a **lower semicontinuous** confining potential $V : \mathbb{R} \to (-\infty, \infty]$ that is finite on a set of positive Lebesgue measure and satisfies the growth condition

$$
\liminf_{|x| \to \infty} \frac{V(x)}{\log |x|} > \max\!\left(2,\; \frac{2}{\beta}\right)
$$

(lower semicontinuity ensures $V$ is locally bounded below, and the growth bound ensures $\int_{\mathbb{R}} (1 + |x|)^{(N - 1)\beta} e^{-\frac{\beta N}{2} V(x)}\, dx < \infty$ for every $N \ge 1$ and every $\beta > 0$). The **one-dimensional $\beta$-ensemble** (or **one-dimensional log-gas**) with potential $V$ is the probability measure $\mathbb{P}_{N,\beta,V}$ on $\mathbb{R}^N$ defined by

$$
d\mathbb{P}_{N,\beta,V}(\lambda_1, \dots, \lambda_N) := \frac{1}{Z_{N,\beta,V}} \prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta \exp\!\left(-\frac{\beta N}{2} \sum_{i=1}^N V(\lambda_i)\right) d\lambda_1 \cdots d\lambda_N,
$$

where the **partition function** $Z_{N,\beta,V} := \int_{\mathbb{R}^N} \prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_{i=1}^N V(\lambda_i)\bigr)\, d\lambda_1 \cdots d\lambda_N \in (0, \infty)$ is strictly positive and finite (with the empty product equal to $1$ at $N = 1$). Taking $V(x) = x^2 / 2$ recovers the Gaussian $\beta$-ensemble.

## Depends on

- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Density of the Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble-weight.md)

## Proof depends on

- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Density of the Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble-weight.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 2, Section 2.6, equation (2.6.1).
- P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs 34, Princeton University Press (2010), [Princeton University Press](https://doi.org/10.1515/9781400835416), Chapter 1, Section 1.4.
- S. Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2015), [EMS](https://doi.org/10.4171/152), Chapter 1.
