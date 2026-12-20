# Near-optimality dimension through packing numbers

Let $\ell$ be a [dissimilarity](dissimilarity.md) on a nonempty set $\mathcal X$ and $f$ the
[mean-payoff function](mean-payoff-function.md) of a family $(\nu_x)_{x \in \mathcal X}$ of measures on $[0, 1]$, such
as the laws of the rewards at the points of $\mathcal X$, with [best mean payoff](best-mean-payoff.md)
$f^* = \sup_{\mathcal X} f$, the supremum in $\mathbb R$, taken to be $0$ when $f$ is not bounded above (for
[probability measures](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) $f$
takes values in $[0, 1]$), and, for a real number $t$, $\mathcal X_t = \{x \in \mathcal X : f(x) \ge f^* - t\}$. Let $c$
be a real number. Whenever the [packing numbers](packing-number.md) $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)$
are defined for all small $\varepsilon > 0$, the *$c$-near-optimality dimension* of $f$ with respect to $\ell$ is

$$
d = \max\Big\{0, \
  \limsup_{\varepsilon \to 0^+} \frac{\log N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)}{\log(1/\varepsilon)}\Big\}
  \in [0, \infty],
$$

with $\log 0 = -\infty$ (any value in $[-\infty, 0]$ gives the same $d$).

## Remarks

*The bound used in the analysis.* If $d < \infty$, then for every real $d' > d$ there is $\varepsilon_{d'} \in (0, 1)$
such that $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) \le \varepsilon^{-d'}$ for every
$0 < \varepsilon \le \varepsilon_{d'}$; this is the form in which the dimension is used (the second step of the proof of
Theorem 6, Appendix A.1, p. 1682).

*Comparison with the deterministic case.* This dimension differs from the
[near-optimality dimension](../near-optimality-dimension.md) of the deterministic case: it counts balls contained in
$\mathcal X_{c\varepsilon}$ rather than centered in it, and it takes the growth rate of that count instead of a pair
$(d, C)$. The deterministic near-optimality dimension is the least exponent $d$ for which some $C$ bounds the count by
$C \varepsilon^{-d}$, the pair $(d, C)$ witnessing that bound.

*The value of $\log 0$.* That any value of $\log 0$ in $[-\infty, 0]$ gives the same $d$ is shown in the Expansion.

*The source.* In Bubeck, Munos, Stoltz and Szepesvári's Definition 4 (p. 1669), $N(\mathcal X, \ell, \varepsilon)$ is the
greatest integer $k$ for which $\mathcal X$ contains $k$ pairwise disjoint open $\ell$-balls of radius $\varepsilon$, which
takes for granted that such a greatest integer exists. Their Definition 5 (Section 4.2, p. 1669) sets the
$c$–near-optimality dimension of $f$ relative to $\ell$, for $c > 0$, equal to
$\max\{0, \limsup_{\varepsilon \to 0} \ln N(\mathcal X_{c\varepsilon}, \ell, \varepsilon)/\ln(\varepsilon^{-1})\}$, and they
do not say how $\ln 0$ is read. Their Example 3 takes $f(x) = 1 - \|x\|^a$ on
$\mathcal X = [0, 1]^D$ for some $a \ge 1$ and some norm $\|\cdot\|$ on $\mathbb R^D$, with $\ell(x, y) = \|x - y\|^a$,
and asserts that the $c$–near-optimality dimension of $f$ relative to $\ell$ is $0$ whatever $c > 0$ is. The sketch they
give (Example 3, Section 4.2, p. 1669) observes that $\mathcal X_{c\varepsilon}$ is the $\|\cdot\|$-ball about $0$ of
radius $(c\varepsilon)^{1/a}$, which is also the $\ell$-ball about $0$ of radius $c\varepsilon$, and that its
$\varepsilon$-packing number for $\ell$ stays below a constant that depends on $D$, $c$ and $a$ alone, so the dimension
relative to the dissimilarity $\ell$ is $0$.

*The setting.* The source defines the dimension for the mean-payoff function of its reward laws, probability laws
supported in $[0, 1]$ at the arms of a measurable space (Section 2, p. 1659), and only for $c > 0$ (Definition 5,
p. 1669). This page takes any family of
measures on $[0, 1]$ indexed by a set, and every real $c$. For the [noisy evaluations](noisy-evaluations.md) of the
interaction pages, a Markov kernel, the family is $x \mapsto \nu_x$.

## Expansion

The following is derived here, not stated in the source. In Example 3 take $D = 1$, $a = 2$ and $c = \tfrac14$, so that $f(x) = 1 - x^2$, $\ell(x, y) = |x - y|^2$, $f^* = 1$ and $\mathcal X_{c\varepsilon} = [0, \sqrt\varepsilon/2]$ for $0 < \varepsilon \le 1$. An open ball $B(x, \varepsilon)$ contained in $\mathcal X_{c\varepsilon}$ would have $x \le \sqrt\varepsilon/2$, but then it contains $y = \tfrac34\sqrt\varepsilon \in (\sqrt\varepsilon/2, 1]$, as $\ell(x, y) \le \tfrac9{16}\varepsilon < \varepsilon$. So $N(\mathcal X_{c\varepsilon}, \ell, \varepsilon) = 0$ for $0 < \varepsilon \le 1$, each quotient with $0 < \varepsilon < 1$ is $-\infty$, and $d = 0$, the source's value, which the definition gives through $\log 0 = -\infty$. The same argument applies to every $0 \le c < 1$, with $y$ between $\sqrt{c\varepsilon}$ and $\sqrt\varepsilon$; for $c < 0$, $\mathcal X_{c\varepsilon}$ is empty, as $f \le f^* = 1$. Any value of $\log 0$ in $[-\infty, 0]$ gives the same $d$, $-\infty$ and the value $0$ of the linked real logarithm alike. For $0 < \varepsilon < 1$, $\log(1/\varepsilon) > 0$, so the value of $\log 0$ changes only the quotients at which the packing number is $0$, and keeps them nonpositive; the maximum with $0$ discards nonpositive quotients, and as $t \mapsto \max\{0, t\}$ is nondecreasing and continuous on $[-\infty, \infty]$, $\max\{0, \limsup q\} = \limsup \max\{0, q\}$ for the quotients $q$, where $\max\{0, q\}$ does not depend on that value.

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12
  (2011), 1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 2 (p. 1659), Section 4.2, Definitions 4 and 5
  and Example 3 (p. 1669), and the second step of the proof of Theorem 6 (Appendix A.1, p. 1682).
