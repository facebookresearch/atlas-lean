# Bartlett–Bousquet–Mendelson localized Rademacher fixed-point bound

For an $[a, b]$-valued function class with $0 \le a < b$ satisfying a linear variance-expectation bound $T(f) \le B \, P f$, every function's expectation is uniformly bounded by $\frac{K}{K-1} P_n f$ plus a fixed-point term $O(K r^* / B)$ and an $O((b - a + B K) x / n)$ confidence term.

Let $n \ge 1$, let $X_1, \dots, X_n \stackrel{\text{i.i.d.}}{\sim} P$, and let $\mathcal{F}$ be a countable class of measurable functions taking values in $[a, b]$, where $0 \le a < b$. Assume $T : \mathcal{F} \to [0, \infty)$ satisfies $\operatorname{Var}(f) \le T(f) \le B \, P f$ for all $f \in \mathcal{F}$ and some $B > 0$ (canonically $T(f) = P f^2$). Write $\mathbb{E} R_n(\mathcal{H}) = \mathbb{E}_{X, \varepsilon}\bigl[\sup_{f \in \mathcal{H}} \frac{1}{n} \sum_{i=1}^n \varepsilon_i f(X_i)\bigr]$, and let $\psi : [0, \infty) \to [0, \infty)$ be a sub-root function with unique positive fixed point $r^*$:

1. **Unstarred class (Theorem 3.3, part 1).** If $\psi(r) \ge B \, \mathbb{E} R_n\bigl(\{\,f \in \mathcal{F} : T(f) \le r\,\}\bigr)$ for all $r \ge r^*$, then for every $K > 1$ and $x > 0$, with probability at least $1 - e^{-x}$, every $f \in \mathcal{F}$ satisfies

$$
P f \le \frac{K}{K - 1} P_n f + \frac{704 K}{B} r^* + \frac{x \bigl(11 (b - a) + 26 B K\bigr)}{n}.
$$

2. **Star-hull localization (Theorem 3.3, part 2).** If $T$ extends to $\operatorname{star}(\mathcal{F}, 0)$ satisfying $T(\alpha f) \le \alpha^2 T(f)$ for all $\alpha \in [0, 1]$ and $f \in \mathcal{F}$, and $\psi(r) \ge B \, \mathbb{E} R_n\bigl(\{\,f \in \operatorname{star}(\mathcal{F}, 0) : T(f) \le r\,\}\bigr)$ for all $r \ge r^*$, then the constants sharpen to $\frac{6 K}{B} r^* + \frac{x (11 (b - a) + 5 B K)}{n}$.

## Depends on

- [Bernstein class condition for fast excess-risk rates](bernstein-class-condition.md)
- [Unique positive fixed point of a sub-root function](sub-root-unique-positive-fixed-point.md)
- [Localized Rademacher and Gaussian complexities](localized-rademacher-and-gaussian-complexity.md)

## Proof depends on


- [Bousquet's concentration inequality for suprema of empirical processes](bousquet-talagrand-empirical-process-inequality.md)
- [Localized Rademacher complexity of a star-shaped class is sub-root](star-hull-localized-rademacher-is-sub-root.md)
- [Peeling bound for variance-weighted Rademacher averages](peeling-lemma-localized-empirical-process.md)
- [Uniform law via Rademacher complexity](../../../../../Probability/high-dimensional-probability/uniform-laws-and-rademacher-complexity/uniform-deviation-le-two-mul-rademacher.md)
- [Concentration for variance-weighted empirical suprema](concentration-for-variance-weighted-classes.md)
- [The maximum-weighted class lies in the localized star hull](max-weighted-class-in-local-star-hull.md)
- [Casewise inversion of a one-sided weighted deviation](weighted-deviation-casewise-inversion.md)
- [Radius selection for a square-root deviation bound](square-root-envelope-radius.md)

## Expansion

1. **Unstarred complexity estimate.** Apply the one-sided symmetrization bound to the geometrically weighted function class. The linked geometric peeling bound needs $0$ in the class, because the Rademacher suprema are signed, and $\mathcal F$ need not contain it. So the comparison has to be adapted to $\mathcal F$ or replaced. For an example without $0$, take $n=1$, $B=1$ and the two constant functions $12$ and $13$ with $T(12)=0$ and $T(13)=4$. The constant envelope $\psi=\tfrac12$ meets its hypotheses, since $\mathbb E\max(12\varepsilon,13\varepsilon)=\tfrac12$. For $r=3$ and $\lambda=4$ the weighted functions are $12$ and $\tfrac{13}{4}$, with Rademacher average $\tfrac12\bigl(12-\tfrac{13}{4}\bigr)=\tfrac{35}{8}$, which is larger than $5\psi(r)/B=\tfrac52$. In the star-hull branch, the maximum-weighted class lies in the localized star hull, so monotonicity gives the required comparison after symmetrization.
2. **Uniform inversion and constants.** Once the complexity bound gives a deviation envelope $A\sqrt r+C$, use the radius estimate with $s=\lambda BK$ for geometric weights or $s=BK$ for maximum weights, and check $r\ge r^*$. The casewise inversion yields the multiplicative bound above the threshold $T(f)>r$ and an additive comparison when $T(f)\le r$. Since $a\ge0$ gives $P_nf\ge0$, the additive comparison implies the multiplicative one with the same remainder. Verify the displayed constants in both branches. Without $a\ge0$ the bound is false as displayed: take $n=x=1$, $\mathcal F=\{0,f\}$ with $f(X_1)$ equal to $-1$ or $3$ with probability $\tfrac12$ each, $T=\operatorname{Var}$, $B=4$, $\psi\equiv4$ (so $r^*=4$) and $K=1.0001$. On $f(X_1)=-1$, an event of probability $\tfrac12>e^{-1}$, both right-hand sides are negative while $Pf=1$.

## Sources

- P. L. Bartlett, O. Bousquet, and S. Mendelson, *Local Rademacher complexities*, The Annals of Statistics 33(4) (2005), 1497–1537, Theorem 3.3 and Lemma 3.8. <https://doi.org/10.1214/009053605000000282>
