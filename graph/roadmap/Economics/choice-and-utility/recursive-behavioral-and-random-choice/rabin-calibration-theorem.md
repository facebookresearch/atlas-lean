# Rabin's calibration theorem

If an expected-utility maximizer with concave utility of wealth turns down a small favorable even-odds gamble at every wealth level, then the same person turns down even-odds gambles with a moderate loss and an arbitrarily large gain.

**Setting.** Wealth is a real number $w \in \mathbb{R}$, and the decision maker evaluates a gamble by the expected value of a utility of final wealth $u\colon \mathbb{R} \to \mathbb{R}$. For $\ell, g \gt 0$, the *even-odds gamble lose $\ell$, gain $g$* at wealth $w$ yields final wealth $w - \ell$ or $w + g$ with probability $1/2$ each, and it is *rejected* at $w$ if $\tfrac12 u(w - \ell) + \tfrac12 u(w + g) \lt u(w)$.

**Theorem (Rabin 2000).** Let $u\colon \mathbb{R} \to \mathbb{R}$ be strictly increasing and concave, and let $0 \lt \ell \lt g$. Suppose that for every $w \in \mathbb{R}$

$$\tfrac12\, u(w - \ell) + \tfrac12\, u(w + g) \lt u(w).$$

Let $k$ be a positive integer with $(g/\ell)^{k-1} \ge 1 + \ell/g$. Then for every $w \in \mathbb{R}$ and every $G \gt 0$

$$\tfrac12\, u\big(w - k(\ell + g)\big) + \tfrac12\, u(w + G) \lt u(w).$$

For example, rejecting lose 100, gain 110 at every wealth level forces rejecting lose 1680, gain any amount. This is the global form of the calibration; Rabin's paper also gives sharper numerical bounds and a version that assumes rejection only on a bounded range of wealth.

**Proof sketch.** Write $h = \ell + g$, $r = \ell/g \lt 1$, and $u'_{-}$ for the left derivative, which is positive and nonincreasing because $u$ is strictly increasing and concave. Rejection at $w = y + \ell$ gives $u(y + h) - u(y + \ell) \lt u(y + \ell) - u(y)$; by concavity the left side is at least $g\,u'_{-}(y + h)$ and the right side at most $\ell\,u'_{-}(y)$, so $u'_{-}(y + h) \lt r\,u'_{-}(y)$ for every $y$. Integrating $u'$ over the blocks $[w + jh, w + (j+1)h]$ gives $u(w + G) - u(w) \le h\,u'_{-}(w) \sum_{j \ge 0} r^{j} = h\,u'_{-}(w)/(1 - r)$. Integrating over the blocks $[w - (j+1)h, w - jh]$ with $j = 0, \dots, k-1$ and using $u'_{-}(w - jh) \gt r^{-j} u'_{-}(w)$ for $j \ge 1$ gives $u(w) - u(w - kh) \gt h\,u'_{-}(w) \sum_{j=0}^{k-1} r^{-j}$ (here $k \ge 2$, since $k = 1$ violates the hypothesis on $k$). The hypothesis on $k$ is equivalent to $\sum_{j=0}^{k-1} r^{-j} \ge 1/(1-r)$, so the utility loss exceeds the utility gain, which is the claim.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Proof depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)

## Sources

- Matthew Rabin, "Risk Aversion and Expected-Utility Theory: A Calibration Theorem", *Econometrica* 68(5):1281–1292, 2000, [doi:10.1111/1468-0262.00158](https://doi.org/10.1111/1468-0262.00158).
