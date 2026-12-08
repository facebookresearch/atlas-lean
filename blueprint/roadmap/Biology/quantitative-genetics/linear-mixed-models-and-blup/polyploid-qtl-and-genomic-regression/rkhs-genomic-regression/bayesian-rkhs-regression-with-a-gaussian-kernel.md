# Bayesian RKHS regression with a Gaussian kernel

Let $n$ and $p \ge 1$ be natural numbers, let $x_1, \dots, x_n \in \mathbb R^p$ be the marker genotype vectors of $n$ individuals, and let $K : \mathbb R^p \times \mathbb R^p \to \mathbb R$ be a **positive semidefinite kernel**: for all points $z_1, \dots, z_m \in \mathbb R^p$, the matrix $\{K(z_j, z_{j'})\}$ is symmetric positive semidefinite. Write $\mathbf K = \{K(x_i, x_{i'})\}$ for the $n \times n$ kernel matrix.

**Model.** Let $\nu_u, S_u, \nu_\varepsilon, S_\varepsilon > 0$, and let $\pi$ be the prior on the parameters $(\mu, \sigma_u^2, \sigma_\varepsilon^2) \in \mathbb R^3$ that is the product of Lebesgue measure (a flat prior) on $\mu$, the scaled inverse-$\chi^2$ law with $\nu_u$ degrees of freedom and scale $S_u$ on $\sigma_u^2$, and the scaled inverse-$\chi^2$ law with $\nu_\varepsilon$ degrees of freedom and scale $S_\varepsilon$ on $\sigma_\varepsilon^2$; the scaled inverse-$\chi^2$ law with $\nu$ degrees of freedom and scale $S$ is the law of $\nu S / Q$ for $Q \sim \chi^2_\nu$. Then there is a Markov kernel $\kappa$ from the parameters to pairs $(u, \varepsilon) \in \mathbb R^n \times \mathbb R^n$ such that, for every $\mu$ and all $\sigma_u^2, \sigma_\varepsilon^2 > 0$, $\kappa(\mu, \sigma_u^2, \sigma_\varepsilon^2)$ is the law of independent $u \sim N(\mathbf 0, \sigma_u^2 \mathbf K)$ and $\varepsilon \sim N(\mathbf 0, \sigma_\varepsilon^2 I)$, and the image of $\pi \otimes \kappa$ under $y = \mathbf 1\mu + u + \varepsilon$ is the mixture $\int N(\mathbf 1\mu, \sigma_u^2 \mathbf K + \sigma_\varepsilon^2 I)\, d\pi(\mu, \sigma_u^2, \sigma_\varepsilon^2)$.

**Gaussian kernel.** For $h \in \mathbb R$ and $a, b \in \mathbb R^p$ let

$$K_h(a, b) = \exp\Bigl\{-h\, \frac{1}{p}\sum_{k=1}^p (a_k - b_k)^2\Bigr\}.$$

For every $h > 0$, $K_h$ is a positive semidefinite kernel, and $K_h(a, b)$ is non-increasing in $h > 0$. As $h \to 0^+$, $K_h(a, b) \to 1$, and as $h \to \infty$, $K_h(a, b) \to 0$ whenever $a \ne b$. Call $m$ an *off-diagonal median* of an $n \times n$ matrix $A$ when there is a pair $i \ne i'$, at least half of the ordered pairs $(i, i')$ with $i \ne i'$ have $A_{ii'} \le m$, and at least half have $A_{ii'} \ge m$. If $M > 0$ is an off-diagonal median of the matrix of average squared distances $\frac1p \sum_{k=1}^p (x_{ik} - x_{i'k})^2$, then for each $c \in \{\tfrac15, 1, 5\}$, $e^{-c}$ is an off-diagonal median of the kernel matrix $\{K_{c/M}(x_i, x_{i'})\}$.

## Remarks

The source's claims beyond the statement above. After Equation (2): "Note that the structure of the model described by (2) is that of the standard animal model (Quaas and Pollak 1980) with the pedigree-derived numerator relationship matrix (A) replaced by the kernel matrix (K)." Example 5: "If the value of h is too small, the entries of the resulting Gaussian kernel will approach a matrix full of ones; such a kernel will be redundant with the intercept, which is included as fixed effect. On the other hand, if h is too large, the off-diagonal values of the kernel matrix will approach zero, leading to a random effect that is confounded with the error term."

## Sources

- P. Pérez and G. de los Campos, "Genome-Wide Regression and Prediction with the BGLR Statistical Package", *Genetics* (2014), <https://doi.org/10.1534/genetics.114.164442> (PMC4196607; Equation (2), the section on Gaussian processes, Example 4 and Example 5).
