# Maximizer in the Legendre transform of the Heston limiting function

For the function $\Lambda : (p_-, p_+) \to \mathbb{R}$ and its Legendre transform $\Lambda^*$ of the
[limiting cumulant generating function](heston-limiting-cumulant-generating-function.md) of the Heston model, the following hold.

1. $\Lambda$ is smooth and strictly convex on $(p_-, p_+)$, $\Lambda(0) = 0$, $\Lambda(p) > 0$ for $p \ne 0$, and $|\Lambda'(p)| \to \infty$ as $p \to p_-$ or $p \to p_+$.
2. For every $x \in \mathbb{R}$ there is a unique $p^*(x) \in (p_-, p_+)$ with $\Lambda'(p^*(x)) = x$, and $\Lambda^*(x) = p^*(x)\,x - \Lambda(p^*(x))$.
3. $p^*(x) > 0$ for $x > 0$, $p^*(x) < 0$ for $x < 0$ and $p^*(0) = 0$; $\Lambda^*(0) = 0$, and $\Lambda^*(x) > 0$ for $x \ne 0$.

## Depends on

- [Limiting cumulant generating function of the Heston model](heston-limiting-cumulant-generating-function.md)

## Proof depends on

- [The Heston limiting function on a vertical strip](heston-limiting-function-on-a-strip.md)

Items 2 and 3 combine facts that the source states in its Section 2 (the text after (2.3) and after (2.4)): $\Lambda(0) = 0$ and $\Lambda(p) > 0$ for
$p \ne 0$, strict convexity of $\Lambda$, and $|\Lambda'(p)| \to \infty$ as $p \to p_\pm$; it attributes the sign facts of item 3 to Forde and Jacquier
(2009). The derivation follows. Write
$\rho = \cos\varphi$ and $\bar\rho = \sin\varphi$ with $\varphi \in (0, \pi)$ and $c = \sigma\bar\rho/2$; then $(p_-, p_+) = ((\varphi - \pi)/c,\ \varphi/c)$, and with $\theta = \varphi - cp \in (0, \pi)$,
$\bar\rho\cot(cp) - \rho = \sin\theta/\sin(cp)$, so $\Lambda(p) = \frac{y_0}{\sigma}\,\frac{p\sin(cp)}{\sin\theta}$; $\Lambda$ is analytic on $(p_-, p_+)$ by the strip lemma.

*Strict convexity, with $\Lambda'' > 0$ everywhere.* Since $\sin(cp) = \sin(\varphi - \theta)$ $= \bar\rho\cos\theta - \rho\sin\theta$ and $p = (\varphi - \theta)/c$,

$$
\Lambda = \frac{y_0}{\sigma c}\bigl(\bar\rho\,k(\theta) - \rho(\varphi - \theta)\bigr)
$$

with $k(\theta) = (\varphi - \theta)\cot\theta$. Then $k''(\theta)$ $= 2\csc^2\theta\,\bigl(1 + (\varphi - \theta)\cot\theta\bigr)$, and as
$d\theta/dp = -c$, $\Lambda''(p) = \frac{y_0c\bar\rho}{\sigma}\,k''(\theta)$ $= \frac{y_0\bar\rho^2\,m(\theta)}{\sin^3\theta}$ with $m(\theta) = \sin\theta + (\varphi - \theta)\cos\theta$. Since
$m'(\theta) = (\theta - \varphi)\sin\theta$, $m$ decreases on $(0, \varphi]$ and increases on $[\varphi, \pi)$, so $m(\theta) \ge m(\varphi) = \sin\varphi > 0$ on $(0, \pi)$. So $\Lambda'' > 0$ on $(p_-, p_+)$.

*Values and growth.* For $p \ne 0$, $cp \in (\varphi - \pi, \varphi) \subset (-\pi, \pi)$ gives $p\sin(cp) > 0$, and $\sin\theta > 0$, so $\Lambda(p) > 0$; $\Lambda(p) = y_0p^2/2 + O(p^3)$, so
$\Lambda(0) = \Lambda'(0) = 0$. At either endpoint $\sin\theta \to 0$ while $p\sin(cp)$ tends to a positive limit, so $\Lambda \to +\infty$; a convex function tending to $+\infty$ at a
finite endpoint cannot have a derivative bounded near it, and $\Lambda'$ is increasing, so $\Lambda'(p) \to -\infty$ as $p \to p_-$ and $\Lambda'(p) \to +\infty$ as $p \to p_+$.

*Items 2 and 3.* $\Lambda'$ is continuous and strictly increasing from $-\infty$ to $+\infty$, so $\Lambda'(p) = x$ has a unique solution $p^*(x)$; the concave function
$p \mapsto px - \Lambda(p)$ has zero derivative there, so the supremum defining $\Lambda^*(x)$ is attained at $p^*(x)$. Since $\Lambda'(0) = 0$, $p^*(x)$ has the sign of $x$
and $p^*(0) = 0$; $\Lambda^*(x) \ge 0\cdot x - \Lambda(0) = 0$ with equality only if $0$ is the maximizer, that is, $x = 0$.
Elementary facts on trigonometric functions and on monotone functions with a positive derivative are used without pages.

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, Section 2: the text after (2.3) and after (2.4). Read in the authors' accepted manuscript (King's College London repository).
