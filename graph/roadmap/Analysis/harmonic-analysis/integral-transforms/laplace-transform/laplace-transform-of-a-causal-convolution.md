# Laplace transform of a causal convolution

Let $E$ be a complex Banach space, let $h : \mathbb{R} \to \mathbb{C}$ and $x : \mathbb{R} \to E$ be locally integrable and zero on $(-\infty, 0)$, and suppose there are $M \ge 0$ and $\sigma_0 \in \mathbb{R}$ with $|h(t)| \le M e^{\sigma_0 t}$ and $\|x(t)\| \le M e^{\sigma_0 t}$ for almost every $t \ge 0$. Let $(h * x)(t) = \int_0^t h(\tau)\, x(t - \tau)\, d\tau$ for $t \ge 0$ and $(h * x)(t) = 0$ for $t < 0$. Then for every $s \in \mathbb{C}$ with $\operatorname{Re} s > \sigma_0$, the one-sided Laplace transforms of $h$, $x$ and $h * x$ converge at $s$, and

$$\mathcal{L}(h * x)(s) = \mathcal{L}h(s)\, \mathcal{L}x(s).$$

For a matrix-valued kernel acting on vector signals the same identity holds with the matrix product taken in the order $\mathcal{L}h(s)\,\mathcal{L}x(s)$, applying the scalar case entrywise.

## Sources

- M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge University Press, 2014 (free version v1.1), <https://fourierandwavelets.org/FSP_v1.1_2014.pdf>, Section 4.4.6, Definition 4.12 (Laplace transform, p. 379) and Table 4.2, the convolution property $(h * x)(t) \leftrightarrow H(s) X(s)$ with region of convergence containing $\mathrm{ROC}_h \cap \mathrm{ROC}_x$ (p. 380). The one-sided causal statement with exponential bounds is on the page.
