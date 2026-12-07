# Argument function $S(T)$ of the Riemann zeta function

The argument function $S(T)$ measures the continuous variation of $\frac{1}{\pi}\arg \zeta(\tfrac{1}{2} + iT)$ from $+\infty + iT$ to $\tfrac{1}{2} + iT$, giving the oscillatory fluctuation in the Riemann–von Mangoldt zero-counting formula.

For a real number $T > 0$ that is not the imaginary part of any nontrivial zero of the Riemann zeta function $\zeta(s)$, define

$$
S(T) := \frac{1}{\pi} \arg \zeta\!\left(\frac{1}{2} + iT\right),
$$

where $\arg \zeta(s)$ is obtained by continuous variation along the polygonal path consisting of the horizontal ray from $+\infty + iT$ to $\tfrac{1}{2} + iT$, normalized by $\lim_{\sigma \to +\infty} \arg \zeta(\sigma + iT) = 0$. Since $\zeta(s)$ is holomorphic and nonvanishing on the half-plane $\operatorname{Re}(s) > 1$ and has no zeros on the horizontal segment $[\tfrac{1}{2} + iT, +\infty + iT)$ when $T$ is not a zero ordinate, this branch of the argument is uniquely determined.

When $T > 0$ is the ordinate of one or more nontrivial zeros of $\zeta(s)$, the one-sided limits $S(T^+) = \lim_{\varepsilon \downarrow 0} S(T + \varepsilon)$ and $S(T^-) = \lim_{\varepsilon \downarrow 0} S(T - \varepsilon)$ both exist, and one sets

$$
S(T) := \frac{1}{2}\bigl(S(T^+) + S(T^-)\bigr)
$$

(some references alternatively adopt the right-continuous normalization $S(T) = S(T^+)$).

## Depends on

- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)

## Proof depends on

- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)

## Sources

- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Section 9.3, pp. 212–214.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Section 14.1, p. 455.
