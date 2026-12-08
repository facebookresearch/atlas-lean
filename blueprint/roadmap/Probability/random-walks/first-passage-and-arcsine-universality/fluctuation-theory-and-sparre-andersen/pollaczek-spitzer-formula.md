# Pollaczek–Spitzer formula for continuous symmetric random walks

For a continuous symmetric i.i.d. random walk with characteristic function $\hat{f}(k)$, the generating function of the Laplace transform of the running maximum $M_n$ admits an explicit Fourier integral representation.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables whose common distribution is continuous (atomless, $\mathbb{P}(X_1 = x) = 0$ for all $x \in \mathbb{R}$) and symmetric ($X_1 \stackrel{d}{=} -X_1$), with real-valued characteristic function $\hat{f}(k) = \mathbb{E}[e^{i k X_1}] \in [-1, 1]$ for $k \in \mathbb{R}$. Let $M_n = \max_{0 \le j \le n} S_j$ be the running maximum of $S_j = \sum_{r=1}^j X_r$ ($S_0 = 0$). Then for every $s \in (-1, 1)$ and every $\lambda > 0$,

$$
\sum_{n=0}^{\infty} s^n \,\mathbb{E}\bigl[e^{-\lambda M_n}\bigr] = \frac{1}{\sqrt{1 - s}} \exp\!\left(-\frac{\lambda}{\pi} \int_0^{\infty} \frac{\ln\bigl(1 - s\hat{f}(k)\bigr)}{\lambda^2 + k^2}\,dk\right).
$$

For every $s \in (-1, 1)$ and $k \in \mathbb{R}$, $|s\hat{f}(k)| \le |s| < 1$, so $1 - s\hat{f}(k) \in [1 - |s|, 1 + |s|] \subset (0, \infty)$ and the integrand is bounded in magnitude by a constant multiple of $(\lambda^2 + k^2)^{-1}$, hence Lebesgue-integrable on $(0, \infty)$. Setting $\lambda \to 0^+$ recovers $(1 - s)^{-1}$, while setting $\lambda \to \infty$ isolates $\sum_{n=0}^{\infty} s^n \mathbb{P}(M_n = 0) = (1 - s)^{-1/2}$. For the continuous-time Lévy counterpart, see the [Wiener–Hopf factorization for real Lévy processes](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/spitzer-baxter-wiener-hopf-factorization.md).

## Depends on

- [Spitzer's combinatorial identity for random-walk maxima](spitzer-baxter-combinatorial-identity.md)
- [Characteristic function of a finite measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Spitzer's combinatorial identity for random-walk maxima](spitzer-baxter-combinatorial-identity.md)
- [Characteristic function of a finite measure](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Characteristic function of a sum of independent variables](../../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)

## Sources

- F. Pollaczek, *Fonctions caractéristiques de certaines répartitions définies au moyen de la notion d'ordre. Application à la théorie des attentes*, C. R. Acad. Sci. Paris 234 (1952), 2334–2336, [Gallica](https://gallica.bnf.fr/ark:/12148/bpt6k3186w/f2334.item).
- F. Spitzer, *The Wiener–Hopf equation whose kernel is a probability density*, Duke Math. J. 24 (1957), 327–343, [Project Euclid](https://doi.org/10.1215/S0012-7094-57-02439-0).
- S. N. Majumdar, *Universal first-passage properties of discrete-time random walks and Lévy flights on a line: Statistics of the global maximum and records*, Physica A 389 (2010), 4299–4316, [DOI](https://doi.org/10.1016/j.physa.2010.01.021).
