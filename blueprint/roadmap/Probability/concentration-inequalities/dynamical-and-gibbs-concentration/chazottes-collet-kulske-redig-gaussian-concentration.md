# Chazottes–Collet–Külske–Redig Gaussian concentration inequality

If a dependent probability law $\mu$ on $\mathcal{X}^n$ admits an upper-triangular coupling matrix $D$, every separately bounded-difference observable $f$ obeys a sub-Gaussian moment generating function and tail bound governed by $\|D\,\underline{\delta}(f)\|_2^2$, generalizing McDiarmid's inequality beyond independence.

Let $\mu$ be a probability measure on $\mathcal{X}^n$ admitting an upper-triangular coupling matrix $D = (D_{ij})_{1 \le i, j \le n}$, and let $f : \mathcal{X}^n \to \mathbb{R}$ be measurable with finite coordinate oscillation vector $\underline{\delta}(f) = (\delta_1(f), \dots, \delta_n(f))$. For each $i \in \{1, \dots, n\}$, let $\mathcal{F}_i = \sigma(X_1, \dots, X_i)$ and consider the Doob martingale difference

$$
\Delta_i = \mathbb{E}_\mu[f \mid \mathcal{F}_i] - \mathbb{E}_\mu[f \mid \mathcal{F}_{i-1}].
$$

**Coupling bound on martingale-difference range.** For every $i \in \{1, \dots, n\}$ and $\mu$-almost every prefix $x_1^{i-1}$,

$$
\operatorname*{ess\,sup}_{a, b} \Bigl(\mathbb{E}_\mu[f \mid x_1^{i-1}, a] - \mathbb{E}_\mu[f \mid x_1^{i-1}, b]\Bigr) \le \sum_{j=i}^n D_{ij}\,\delta_j(f) = \bigl(D\,\underline{\delta}(f)\bigr)_i.
$$

**Gaussian concentration inequality.** For every $\lambda \in \mathbb{R}$,

$$
\mathbb{E}_\mu\!\left[e^{\lambda (f - \mathbb{E}_\mu[f])}\right] \le \exp\!\left(\frac{\lambda^2}{8}\,\|D\,\underline{\delta}(f)\|_2^2\right),
$$

and whenever $\|D\,\underline{\delta}(f)\|_2 > 0$, for every $t \ge 0$,

$$
\mu\bigl(f - \mathbb{E}_\mu[f] \ge t\bigr) \le \exp\!\left(-\frac{2 t^2}{\|D\,\underline{\delta}(f)\|_2^2}\right) \le \exp\!\left(-\frac{2 t^2}{\|D\|_2^2\,\|\underline{\delta}(f)\|_2^2}\right),
$$

with the same bound on the lower tail $\mu(f - \mathbb{E}_\mu[f] \le -t)$. For $D = I_n$, this recovers McDiarmid's exact constant.

## Depends on

- [Separately bounded-difference observables and coupling matrices](separately-lipschitz-functions-and-coupling-matrix.md)
- [Conditional Hoeffding lemma](../azuma-s-inequality/has-cond-subgaussian-mgf-of-mem-icc-of-c.md)
- [McDiarmid's bounded-differences inequality, finite i.i.d. case](../mcdiarmid-s-inequality/mcdiarmid-one-sided-finite-iid.md)

## Proof depends on

- [Separately bounded-difference observables and coupling matrices](separately-lipschitz-functions-and-coupling-matrix.md)
- [Conditional Hoeffding lemma](../azuma-s-inequality/has-cond-subgaussian-mgf-of-mem-icc-of-c.md)
- [Azuma's inequality](../azuma-s-inequality/azuma-inequality.md)

## Sources

- J.-R. Chazottes, P. Collet, C. Külske, and F. Redig, *Concentration inequalities for random fields via coupling*, Probab. Theory Relat. Fields 137(1–2) (2007), 201–225, Theorem 1, [Springer](https://doi.org/10.1007/s00440-006-0026-1).
- C. McDiarmid, *On the method of bounded differences*, in *Surveys in Combinatorics, 1989*, London Math. Soc. Lecture Note Ser. 141, Cambridge University Press (1989), 148–188, [Cambridge University Press](https://doi.org/10.1017/CBO9781107359949.008).
