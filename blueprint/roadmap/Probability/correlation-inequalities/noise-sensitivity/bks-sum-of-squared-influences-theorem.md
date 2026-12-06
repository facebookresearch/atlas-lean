# Benjamini–Kalai–Schramm sum-of-squared-influences theorem

If the sum of squared coordinate influences $\mathbb{H}(f_n) = \sum_{i=1}^{m_n} \operatorname{Inf}_i(f_n)^2$ tends to $0$, then $(f_n)$ is noise sensitive; for monotone Boolean functions the converse holds as well.

For a Boolean function $f : \{0, 1\}^m \to \{0, 1\}$ and coordinate $1 \le i \le m$, let $\operatorname{Inf}_i(f)$ be the flip probability $\mathbb{P}(f(\omega) \ne f(\omega^{\oplus i}))$ as the influence of bit $i$, and define the **sum of squared influences** $\mathbb{H}(f) := \sum_{i=1}^m \operatorname{Inf}_i(f)^2$. Then:

1. **BKS noise-sensitivity criterion:** if $\lim_{n \to \infty} \mathbb{H}(f_n) = 0$, then for every fixed integer $k \ge 1$, $\sum_{0 < |S| \le k} \hat{f}_n(S)^2 \to 0$ and consequently $(f_n)$ is asymptotically noise sensitive. Quantitatively, by the Keller–Kindler theorem (via hypercontractivity), there exists an absolute constant $c > 0$ such that for every $f : \{0, 1\}^m \to \{0, 1\}$ and $\varepsilon \in (0, 1/2)$, with $W = \mathbb{H}(f)/4$,

    $$
    \operatorname{Cov}\bigl(f(\omega),\, f(\omega^\varepsilon)\bigr) \le 20\, W^{c \varepsilon}.
    $$

2. **Converse for monotone functions:** if each $f_n$ is monotone, then $\hat{f}_n(\{i\}) = -\frac{1}{2}\operatorname{Inf}_i(f_n)$, so $\sum_{|S|=1} \hat{f}_n(S)^2 = \frac{1}{4}\mathbb{H}(f_n)$; therefore $(f_n)$ is noise sensitive if and only if $\mathbb{H}(f_n) \to 0$.

## Depends on

- [Hypercontractivity Theorem (Bonami–Beckner)](../../concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [KKL inequality at $p = 1/2$ from the conditional statement](../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/hypercontractivity-applied-to-discrete-derivativ/bph-kkl.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Proof depends on

- [Hypercontractivity Theorem (Bonami–Beckner)](../../concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [KKL inequality at $p = 1/2$ from the conditional statement](../../../Combinatorics/boolean-functions/kahn-kalai-linial-inequality/hypercontractivity-applied-to-discrete-derivativ/bph-kkl.md)
- [Fourier-spectral characterization of noise sensitivity](bks-fourier-characterization-of-noise-sensitivity.md)

## Sources

- I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, Theorem 1.1 and Theorem 1.2, [Springer](https://doi.org/10.1007/BF02698830).
- C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), [Cambridge University Press](https://doi.org/10.1017/CBO9781139924160), Chapter V, Theorem 5.1 (pp. 68–76).
- N. Keller and G. Kindler, *Quantitative relation between noise sensitivity and influences*, Combinatorica 33 (2013), 45–71, Theorem 4, [Springer](https://doi.org/10.1007/s00493-013-2719-2).
