# Small-ball lower bound for the quadratic empirical process

Under Mendelson's small-ball condition $Q_{\mathcal{F}}(2\tau) > 0$, once the two-sided Rademacher complexity satisfies $\mathcal{R}_N(\mathcal{F}) \le \tau Q_{\mathcal{F}}(2\tau) / 16$, the empirical $L^2$ norm $\|f\|_{L^2(P_N)}^2$ is uniformly bounded below by $\tau^2 Q_{\mathcal{F}}(2\tau) / 2$ with probability at least $1 - 2 \exp(-N Q_{\mathcal{F}}^2(2\tau)/8)$.

Let $N \ge 1$, let $X_1, \dots, X_N \stackrel{\text{i.i.d.}}{\sim} P$, and let $\mathcal{F}$ be a countable class of measurable real-valued functions on $(\mathcal{X}, P)$ with uniform small-ball function $Q_{\mathcal{F}}(u) = \inf_{f \in \mathcal{F}} \mathbb{P}(|f(X)| \ge u)$. Define the two-sided Rademacher complexity $\mathcal{R}_N(\mathcal{F}) = \mathbb{E}\bigl[\sup_{f \in \mathcal{F}} \bigl|\frac{1}{N} \sum_{i=1}^N \varepsilon_i f(X_i)\bigr|\bigr]$. Suppose there exists $\tau > 0$ such that $Q_{\mathcal{F}}(2\tau) > 0$ and

$$
\mathcal{R}_N(\mathcal{F}) \le \frac{\tau \, Q_{\mathcal{F}}(2\tau)}{16}.
$$

Then (Koltchinskii–Mendelson Theorem 2.1) with probability at least $1 - 2 \exp\bigl(-N Q_{\mathcal{F}}^2(2\tau) / 8\bigr)$,

$$
\inf_{f \in \mathcal{F}} \frac{1}{N} \sum_{i=1}^N f(X_i)^2 \ge \frac{\tau^2 Q_{\mathcal{F}}(2\tau)}{2}.
$$

Because the lower bound requires no upper-tail decay or uniform boundedness on $\mathcal{F}$, it provides uniform one-sided empirical $L^2$ isometry for heavy-tailed function classes.

## Depends on

- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/rademacher-complexity.md)

## Proof depends on

- [Mendelson's small-ball condition](mendelson-small-ball-condition.md)
- [Rademacher generalization bound for bounded function classes](../rademacher-generalization-bound.md)

## Sources

- V. Koltchinskii and S. Mendelson, *Bounding the smallest singular value of a random matrix without concentration*, International Mathematics Research Notices 2015(23) (2015), 12991–13008, Theorem 2.1. <https://doi.org/10.1093/imrn/rnv096>
- S. Mendelson, *Learning without concentration*, Journal of the ACM 62(3) (2015), Article 21, 1–25, Theorem 5.4 and Corollary 5.5. <https://doi.org/10.1145/2699439>
