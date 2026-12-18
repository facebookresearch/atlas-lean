# Fat-shattering dimension characterizes uniform convergence and learnability

Alon, Ben-David, Cesa-Bianchi and Haussler showed that a class of functions with values in the unit interval has uniform laws of large numbers over all distributions exactly when its fat-shattering dimension is finite at every scale.

**Theorem (Alon–Ben-David–Cesa-Bianchi–Haussler, 1997).** Let $X$ be a set and $F$ a class of functions $f : X \to [0, 1]$, satisfying measurability conditions under which the suprema below are random variables (for example, $X$ countable). For $\gamma > 0$, $\mathrm{fat}_\gamma(F)$ is the largest $n$ (or $\infty$) such that some $x_1, \ldots, x_n \in X$ and $r_1, \ldots, r_n \in \mathbb{R}$ satisfy: for every $b \in \{0,1\}^n$ there is $f \in F$ with $f(x_i) \ge r_i + \gamma$ when $b_i = 1$ and $f(x_i) \le r_i - \gamma$ when $b_i = 0$. Then the following are equivalent:

1. $F$ is a uniform Glivenko–Cantelli class: for every $\varepsilon > 0$, $\sup_P \Pr_{S \sim P^m}\bigl[\sup_{f \in F}|\frac1m\sum_{i=1}^m f(x_i) - \mathbb{E}_P f| > \varepsilon\bigr] \to 0$ as $m \to \infty$, the supremum over all probability measures $P$ on $X$;
2. $\mathrm{fat}_\gamma(F) < \infty$ for every $\gamma > 0$;
3. $F$ is learnable, by some (possibly improper) learner, in the agnostic model with respect to the absolute loss $|f(x) - y|$, over all distributions on $X \times [0, 1]$.

## Expansion

(2) ⇒ (1): symmetrize with a ghost sample and bound the empirical $L_\infty$ covering numbers of $F$ on $2m$ points at scale $\gamma$ by a combinatorial lemma: $\mathcal{N}_\infty(\gamma, F, 2m) \le 2(2m b^2)^{\lceil \mathrm{fat}_{\gamma/4}(F)\log_2(2em/\mathrm{fat}) \rceil}$-type bounds with $b = \lceil 2/\gamma \rceil$, a scale-sensitive analogue of the Sauer–Shelah lemma proved by discretizing values. (1) ⇒ (3): empirical risk minimization over the loss class, whose uniform convergence follows from that of $F$ since $(f, (x, y)) \mapsto |f(x) - y|$ preserves the fat-shattering dimension up to constants. (3) ⇒ (2): suppose $\mathrm{fat}_\gamma(F) = \infty$ for some $\gamma \in (0, 1/2]$, and fix a sample size $m$. Take a $\gamma$-shattered set $x_1, \ldots, x_N$ with witnesses $r_i$, $N \ge m/\gamma$, let the marginal be uniform on these points, and let the labels be $y_i \in \{0, 1\}$ chosen independently and uniformly at random (labels $r_i \pm \gamma$ would not work, since a witness may overshoot them). For the sign pattern $b = y$ the shattering witness $f_y$ satisfies $f_y(x_i) \ge r_i + \gamma$ if $y_i = 1$ and $f_y(x_i) \le r_i - \gamma$ if $y_i = 0$, so its absolute loss at $x_i$, averaged over $y_i$, is at most $\frac12\bigl((1 - r_i - \gamma) + (r_i - \gamma)\bigr) = \frac12 - \gamma$. On a point not in the sample, any prediction has expected absolute loss exactly $1/2$ against a uniform label in $\{0, 1\}$, and the sample covers at most an $m/N \le \gamma$ fraction of the points. Hence, averaged over $y$ and the sample, the learner's risk minus $\inf_{f \in F}$ risk is at least $\gamma - m/(2N) \ge \gamma/2$; since this excess is at most $1$, it is at least $\gamma/4$ with probability at least $\gamma/4$, and fixing a good label vector $y$ gives a single distribution on which the learner fails for accuracy $\gamma/4$ and confidence $\gamma/4$, for every $m$.

Key unstated prerequisites needed before this node is ready for formalization:

- The fat-shattering dimension and the scale-sensitive Sauer–Shelah lemma for $L_\infty$ covering numbers.
- Symmetrization by a ghost sample.
- The lower-bound construction from fat-shattered sets with random witness-based labels.

## Depends on

- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)

## Proof depends on

- [VC classes have uniform convergence (upper half of the quantitative fundamental theorem)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/vc-classes-have-uniform-convergence.md)
- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Sources

- N. Alon, S. Ben-David, N. Cesa-Bianchi and D. Haussler, "Scale-sensitive dimensions, uniform convergence, and learnability", Journal of the ACM 44(4) (1997), 615–631, [doi:10.1145/263867.263927](https://doi.org/10.1145/263867.263927) (main characterization theorems for uniform Glivenko–Cantelli classes and absolute-loss learnability).
