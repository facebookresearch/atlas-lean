# Likelihood-ratio optimality of the discriminative reconstruction hinge loss

**Setting (non-B DNA as novelty detection).** Let $x$ be a window of nanopore translocation times, $y \in \{0, 1\}$ the absence or presence of a non-B DNA structure, and $s \in \{0, 1\}$ the absence or presence of a non-B sequence motif, with joint law $p(x, y, s)$, where $p(y = 0, s = 0) > 0$ and $p(s = 1) > 0$. B-DNA training data $X^B$ are drawn from $p(x \mid y = 0, s = 0)$. Motif-containing windows $X^N$ are drawn from $p(x \mid s = 1)$, a mixture of structured ($y = 1$) and unstructured ($y = 0$) windows. The task is to tell $y = 1$ from $y = 0$ inside $X^N$.

**Loss.** With an encoder $F_\theta$, decoder $G_\phi$, reconstruction loss $d \ge 0$, margin $\delta > 0$, weight $\omega > 0$ and a goodness-of-fit regularizer $T$ applied to the encoded B-DNA minibatch, the discriminative autoencoder minimizes

$$\frac{1}{n_B} \sum_{i=1}^{n_B} d\bigl(x_i, G_\phi(F_\theta(x_i))\bigr) + \frac{\omega}{n_N} \sum_{i=1}^{n_N} \max\bigl(0, \delta - d(z_i, G_\phi(F_\theta(z_i)))\bigr) \pm \lambda\, T\bigl(\{F_\theta(x_i)\}\bigr),$$

with $x_i \in X^B$ and $z_i \in X^N$, a regularization parameter $\lambda \ge 0$, and the sign of the regularizer fixed by the direction of the test statistic $T$ (as in the source's Eqs. (1)-(2)). B-DNA should reconstruct well, motif windows are pushed beyond the margin, and the regularizer makes the encoded B-DNA close to Gaussian.

**Proposition.** Let $K(x) = \delta^{-1} d(x, G_\phi(F_\theta(x)))$ and let

$$J(K) = \mathbb{E}\bigl[\delta K(x)\bigr] + \omega\, \mathbb{E}\bigl[\max(0, \delta - \delta K(x))\bigr]$$

be the population version of the first two terms, the first expectation under $p(x \mid y = 0, s = 0)$ and the second under $p(x \mid s = 1)$. The likelihood-ratio rule $K^\star$ minimizes $J$ over measurable $K \ge 0$:

$$K^\star(x) = \begin{cases} 0 & \text{if } c\, p(x, s = 1) \le p(x, y = 0, s = 0), \\ 1 & \text{if } c\, p(x, s = 1) > p(x, y = 0, s = 0), \end{cases} \qquad c = \frac{\omega\, p(y = 0, s = 0)}{p(s = 1)} .$$

Moreover, if $(1 + c)\, p(x, y = 0, s = 1) < \tfrac12\, p(x, y = 0)$, then $\tilde K(x) \ge K^\star(x)$, where $\tilde K(x) = 1$ iff $2c\, p(x, y = 1) > p(x, y = 0)$ is the likelihood-ratio classifier of structure itself. So, where $(1 + c)\, p(x, y = 0, s = 1) < \tfrac12\, p(x, y = 0)$, every window that $K^\star$ flags is also flagged by $\tilde K$; when this holds at every $x$, $K^\star$ can be read as a classifier of $y = 1$ versus $y = 0$ whose calls are a subset of those of $\tilde K$, so that it is at most as powerful as $\tilde K$.

**Calibrated calls.** For each motif window $z$, a statistic $S$ (robust Mahalanobis distance of $F_\theta(z)$ combined with $L_1$ reconstruction error) is compared with its empirical distribution on held-out B-DNA $X^B_{te}$. The lower-tail p-value is

$$p = \frac{\#\{x \in X^B_{te} : S(x) \le S(z)\}}{|X^B_{te}|},$$

with the upper tail $1 - p$, and the Benjamini–Hochberg procedure at level $\alpha$ is applied over all motif windows.

## Remarks

The source states that "the optimal $K^\star = \arg\min_K J(K)$ is determined by the likelihood ratio $p(x, s = 1)/p(x, y = 0, s = 0)$. Explicitly," $K^\star$ is the rule above (Section 4.2, Proposition 1, Eq. (3)); this fails, see the Expansion. It leaves implicit that $p(y = 0, s = 0) > 0$ and $p(s = 1) > 0$, which its threshold $c$ and the conditional laws $p(x \mid y = 0, s = 0)$ and $p(x \mid s = 1)$ presuppose (Sections 3 and 4.2).

After Proposition 1, whose "Furthermore" is conditional ("if $(1+c)p(x,y=0,s=1)<\frac12 p(x,y=0)$, … then $\tilde K(x) \ge K^*(x)$"), the source argues: "since $\tilde K(x) \ge K^*(x)$, whenever $K^*(x)=1$, $\tilde K(x)=1$, so $K^*$ can, in fact, be interpreted as a classifier of $y=0$ versus $y=1$, whose calls are a subset of the calls made by $\tilde K$. Therefore, $K^*$ is less powerful than $\tilde K$" (Section 4.2), without the hypothesis; the inclusion of calls fails without it, and "less powerful" fails even with it, see the Expansion.

## Expansion

Since $d \ge 0$, $K \ge 0$. Values $K > 1$ leave the second term at $0$ and do not decrease the first, so it suffices to minimize pointwise over $K(x) \in [0, 1]$. There the integrand is

$$\delta K(x)\bigl[p(x \mid y = 0, s = 0) - \omega\, p(x \mid s = 1)\bigr] + \text{const},$$

which is linear in $K(x)$. The minimum over $[0, 1]$ is at $K = 1$ when $\omega\, p(x \mid s = 1) > p(x \mid y = 0, s = 0)$, at $K = 0$ when $\omega\, p(x \mid s = 1) < p(x \mid y = 0, s = 0)$, and at every $K(x) \in [0, 1]$ when they are equal, where $K^\star$ takes $0$. Rewriting the conditional densities as joint densities over $p(s = 1)$ and $p(y = 0, s = 0)$ gives the threshold $c$. $K^\star$ involves the motif label $s$, so on its own it does not classify structure. Where the hypothesis of the comparison with $\tilde K$ holds, its calls are a subset of those of the structure-based likelihood-ratio test. Applied to human nanopore data, motif windows of every non-B type showed significantly shifted translocation-time quantiles relative to B-DNA. At FDR level $0.2$ the method made the most calls on most non-B types.

Derived here, not stated in the source: the minimizer of $J$ is not unique. With a single window $x_0$, so that $p(x_0 \mid y = 0, s = 0) = p(x_0 \mid s = 1) = 1$, and $\omega = \delta = 1$, the window is a tie, $c\, p(x_0, s = 1) = p(x_0, y = 0, s = 0)$, and $J(K) = K + \max(0, 1 - K)$, so every constant $K \in [0, 1]$ minimizes $J$, while $K^\star = 0$. Where $p(x \mid y = 0, s = 0) = 0 < p(x \mid s = 1)$, every value $K(x) \ge 1$ gives the integrand the same value $0$, so a minimizer can exceed $1$ there. What holds is uniqueness off the ties after truncation at $1$: if $p(y = 0, s = 0) > 0$, every measurable $K \ge 0$ with $K(x)\, p(x, y = 0, s = 0)$ integrable and $J(K) \le J(K^\star)$ has $\min(K(x), 1) = K^\star(x)$ for almost every $x$ outside the tie set $\{x : c\, p(x, s = 1) = p(x, y = 0, s = 0)\}$, since the integrand is linear in $K(x)$ on $[0, 1]$, does not decrease beyond $1$, and has the minimum $\delta \min\bigl(p(x \mid y = 0, s = 0), \omega\, p(x \mid s = 1)\bigr)$, attained in $[0, 1]$ only at $K^\star(x)$ off the ties.

Derived here, not stated in the source: without its hypothesis the comparison with $\tilde K$ fails. Take four windows $x_1, \dots, x_4$ with the counting measure, $\omega = 13/20$, and $26\, p(x_i, y, s)$ for $(y, s) = (0, 0), (0, 1), (1, 0), (1, 1)$ equal to $6, 0, 0, 1$ at $x_1$, $1, 0, 1, 5$ at $x_2$, $1, 4, 0, 1$ at $x_3$ and $2, 0, 2, 2$ at $x_4$. Then $p(y = 0, s = 0) = 5/13$, $p(s = 1) = 1/2$ and $c = 1/2$. At $x_3$, $c\, p(x_3, s = 1) = 5/52 > 1/26 = p(x_3, y = 0, s = 0)$, so $K^\star(x_3) = 1$, while $2c\, p(x_3, y = 1) = 1/26 \le 5/26 = p(x_3, y = 0)$, so $\tilde K(x_3) = 0$; there the hypothesis fails, as $(1 + c)\, p(x_3, y = 0, s = 1) = 3/13 \ge 5/52 = \tfrac12\, p(x_3, y = 0)$. So $K^\star$ flags a window that $\tilde K$ does not, and its calls are not a subset of those of $\tilde K$. Even where the hypothesis holds at every $x$, $K^\star$ need not be less powerful than $\tilde K$. Take two windows $x_1, x_2$ with the counting measure, $\omega = 1/2$, and $4\, p(x_i, y, s)$ for $(y, s) = (0, 0), (0, 1), (1, 0), (1, 1)$ equal to $1, 0, 0, 1$ at $x_1$ and $2, 0, 0, 0$ at $x_2$. Then $p(y = 0, s = 0) = 3/4$, $p(s = 1) = 1/4$ and $c = 3/2$, and $p(x_i, y = 0, s = 1) = 0$ at both windows, so the hypothesis holds at both. Both rules flag $x_1$, as $c\, p(x_1, s = 1) = 3/8 > 1/4 = p(x_1, y = 0, s = 0)$ and $2c\, p(x_1, y = 1) = 3/4 > 1/4 = p(x_1, y = 0)$, and neither flags $x_2$, where $p(x_2, s = 1) = p(x_2, y = 1) = 0$; so $K^\star = \tilde K$, and the two rules make the same calls.

## Sources

- M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi, D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B DNA structures", Bioinformatics 39 (2023) i242–i251, Section 3, Section 4.2, Equations (1)–(5), Proposition 1 and Section 4.2.1, <https://doi.org/10.1093/bioinformatics/btad220> (PMC10311326).
