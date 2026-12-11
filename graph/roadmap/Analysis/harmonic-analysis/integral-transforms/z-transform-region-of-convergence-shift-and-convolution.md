# The z-transform: region of convergence, shifts and convolution

For a sequence $x : \mathbb{Z} \to \mathbb{C}$ and $z \in \mathbb{C} \setminus \{0\}$, the z-transform is $X(z) = \sum_{n \in \mathbb{Z}} x_n z^{-n}$, taken where the series converges absolutely. Those $z$ form its region of convergence $\mathrm{ROC}_x$. Whether $z \in \mathrm{ROC}_x$ depends only on $|z|$, and the radii $|z|$ that occur form an interval: if $r_1 < r < r_2$ and $r_1, r_2$ occur, then $r^{-n} \le r_1^{-n}$ for $n \ge 0$ and $r^{-n} \le r_2^{-n}$ for $n < 0$, so $r$ occurs. Hence $\mathrm{ROC}_x$ is empty, a circle, or an annulus between radii $0 \le r_- < r_+ \le \infty$ that may contain either boundary circle.

1. **Geometric sequences.** Let $\alpha \ne 0$. The right-sided sequence $x_n = \alpha^n$ for $n \ge 0$, $x_n = 0$ for $n < 0$, has $\mathrm{ROC}_x = \{|z| > |\alpha|\}$ and $X(z) = \frac{1}{1 - \alpha z^{-1}} = \frac{z}{z - \alpha}$ there. The left-sided sequence $y_n = -\alpha^n$ for $n \le -1$, $y_n = 0$ for $n \ge 0$, has $\mathrm{ROC}_y = \{0 < |z| < |\alpha|\}$ and $Y(z) = \frac{z}{z - \alpha}$ there. The two transforms are given by the same expression on disjoint regions, so a transform determines its sequence only together with its region of convergence.
2. **Shift.** For $n_0 \in \mathbb{Z}$, the sequence $(x_{n - n_0})_n$ has the same region of convergence in $\mathbb{C} \setminus \{0\}$ and transform $z^{-n_0} X(z)$.
3. **Convolution.** If $z \in \mathrm{ROC}_h \cap \mathrm{ROC}_x$, then for every $n$ the series $(h * x)_n = \sum_{k} h_k x_{n-k}$ converges absolutely, $z \in \mathrm{ROC}_{h * x}$, and the transform of $h * x$ at $z$ is $H(z) X(z)$.
4. **One-sided transform.** Put $X_+(z) = \sum_{n \ge 0} x_n z^{-n}$, the transform of $(x_n \mathbf{1}_{n \ge 0})_n$, wherever $\sum_{n \ge 0} |x_n| |z|^{-n} < \infty$. There the advanced sequence $x'_n = x_{n+1}$ satisfies $X'_+(z) = z\,(X_+(z) - x_0)$. For one-sided sequences the convolution of part 3 is the finite sum $\sum_{k=0}^{n} h_k x_{n-k}$, with one-sided transform $H_+(z) X_+(z)$ wherever both one-sided series converge absolutely.

Part 1 sums geometric series: $\sum_{n \ge 0} (\alpha/z)^n$ converges absolutely exactly when $|z| > |\alpha|$, and $-\sum_{m \ge 1} (z/\alpha)^m$ exactly when $|z| < |\alpha|$. Part 2 reindexes. Part 3 is Fubini for the absolutely summable double series $\sum_n \sum_k h_k z^{-k} x_{n-k} z^{-(n-k)}$. Part 4 reindexes $\sum_{n \ge 0} x_{n+1} z^{-n} = z \sum_{m \ge 1} x_m z^{-m}$, and applies part 3 to one-sided sequences.

## Remarks

See also these pages on the bilateral z-transform:

- for the region of convergence, [points of equal modulus](bilateral-z-transform/mem-roc-iff-of-norm-eq.md) and [the interval of radii](bilateral-z-transform/ord-connected-roc-radii.md), which state that two points of equal modulus are both in it or both outside it, and that its positive radii form an interval, possibly empty or a single radius;
- for part 1, [the right-sided geometric transform](bilateral-z-transform/z-transform-geom-right.md) and [the left-sided geometric transform](bilateral-z-transform/z-transform-geom-left.md), which give $z/(z-\alpha)$ on the respective regions, and [their disjoint regions](bilateral-z-transform/roc-geom-right-disjoint-geom-left.md);
- for part 2, [the shifted region](bilateral-z-transform/roc-shift.md) and [the shifted transform](bilateral-z-transform/z-transform-shift.md), which state that an integer delay or advance leaves the region unchanged and that a delay by $n_0$ multiplies the transform by $z^{-n_0}$;
- for part 3, [the region of a convolution](bilateral-z-transform/mem-roc-int-conv.md) and [the transform of a convolution](bilateral-z-transform/z-transform-int-conv.md), which state that the region of $h * x$ contains the intersection of the two regions and that the transform factors there;
- for part 4, [the advanced one-sided transform](bilateral-z-transform/z-transform-one-sided-advance.md) and [the one-sided causal convolution](bilateral-z-transform/z-transform-one-sided-causal-conv.md), which state its two formulas.

## Depends on

- [Convolution of sequences on the integers](../../banach-spaces/sequence-spaces/convolution-on-p/int-conv.md): the convolution $h * x$ of part 3

## Sources

- M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*, Cambridge University Press, 2014 (free version v1.1), <https://fourierandwavelets.org/FSP_v1.1_2014.pdf>, Section 3.5: Definition 3.12 (z-transform and region of convergence, p. 235), the right- and left-sided geometric sequences (3.128a)–(3.128b) (pp. 236–237), the shift property (3.137) (p. 241) and the convolution property with region of convergence containing $\mathrm{ROC}_h \cap \mathrm{ROC}_x$ (Example 3.23 and the table of z-transform properties, pp. 242–243).
