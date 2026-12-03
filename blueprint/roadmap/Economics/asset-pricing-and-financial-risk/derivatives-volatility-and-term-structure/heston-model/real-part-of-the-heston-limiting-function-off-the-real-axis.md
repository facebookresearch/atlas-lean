# The real part of the Heston limiting function is largest on the real axis

For the holomorphic extension of the Heston limiting function to the [vertical strip](heston-limiting-function-on-a-strip.md) $S$, and every
$p \in (p_-, p_+)$:

1. the function $q \mapsto \mathrm{Re}\,\Lambda(p + iq)$ on $\mathbb{R}$ has a unique maximum, at $q = 0$;
2. $\mathrm{Re}\,\Lambda(p + iq) \to -\infty$ as $|q| \to \infty$.

Equivalently, for each real $x$ and each $k_i \in (p_-, p_+)$, the map $k_r \mapsto \mathrm{Re}\bigl(-ikx - \Lambda(-ik)\bigr)$, $k = k_r + ik_i$, has a unique minimum at $k_r = 0$
and tends to $+\infty$ as $|k_r| \to \infty$, since $\mathrm{Re}(-ikx - \Lambda(-ik))$ $= k_ix - \mathrm{Re}\,\Lambda(k_i - ik_r)$.

## Depends on

- [The Heston limiting function on a vertical strip](heston-limiting-function-on-a-strip.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

Write $M = M_p$ and $N = N_p$ as on the strip page, so $\mathrm{Re}\,\Lambda(p + iq) = y_0M(q)/(\sigma N(q))$ with $N > 0$. The argument: both $M$ and $N$ are even in $q$, and the substitution $(p, \rho) \mapsto (-p, -\rho)$ preserves $M/N$, so it suffices to take
$q > 0$ and $p \ge 0$. There $N'(q) = \bar\rho\sigma\sinh(q\bar\rho\sigma) > 0$ and $M'(q)/N'(q) = -1/\sigma - p\rho - q\bar\rho\coth(q\bar\rho\sigma)$ $< -p\rho - 2/\sigma$, since $y\coth y > 1$ for
$y > 0$. If $-p\rho - 2/\sigma \le M(0)/N(0)$, then $M'(u) < \frac{M(0)}{N(0)}N'(u)$ for $u > 0$, and integrating over $[0, q]$ gives $M(q) < \frac{M(0)}{N(0)}N(q)$, which is item 1. It remains
to check $p\rho + M(0)/N(0) > -2/\sigma$. With $\theta = \varphi - cp \in (0, \varphi]$, the identity $\rho\sin(\varphi - cp) + \sin(cp) = \bar\rho\cos(\varphi - cp)$ gives
$p\rho + M(0)/N(0) = p\rho + \sigma\Lambda(p)/y_0$ $= p\bar\rho\cot\theta = \frac{2}{\sigma}(\varphi - \theta)\cot\theta$. If $\theta \le \pi/2$ this is nonnegative. If $\theta > \pi/2$, put $s = \pi - \theta \in (0, \pi/2)$:
then $0 \le \varphi - \theta < \pi - \theta = s$ and $|\cot\theta| = \cot s$, so $(\varphi - \theta)|\cot\theta| < s\cot s < 1$, since $\tan s > s$. In both cases the bound holds. Item 2: as
$|q| \to \infty$,

$$
M(q)/N(q) = \bigl(-q\bar\rho\sinh(q\bar\rho\sigma) + O(\cosh(q\bar\rho\sigma))\bigr)/\bigl(\cosh(q\bar\rho\sigma) + O(1)\bigr) \to -\infty.
$$

Elementary facts on the hyperbolic functions
and $\tan s > s$ are used without pages.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Lemma 6.4 and its proof, and Remark 6.5. Read in the authors' accepted manuscript (King's College London repository).
