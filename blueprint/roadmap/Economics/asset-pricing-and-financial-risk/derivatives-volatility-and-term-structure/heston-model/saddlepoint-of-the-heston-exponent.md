# Saddlepoint of the exponent in the Heston call-price integral

Let $Z = \{k \in \mathbb{C} : \mathrm{Im}\,k \in (p_-, p_+)\}$ and, for real $x$, define $F(k) = -ikx - \Lambda(-ik)$ for $k \in Z$, where $\Lambda$ is the holomorphic extension of the
Heston limiting function to the [vertical strip](heston-limiting-function-on-a-strip.md) (note $\mathrm{Re}(-ik) = \mathrm{Im}\,k$). Then $F$ is holomorphic on $Z$, its complex
derivative vanishes at $k^*(x) = ip^*(x)$, where $p^*(x)$ is the [maximizer in the Legendre transform](maximizer-in-the-legendre-transform-of-the-heston-function.md), and
$F(k^*(x)) = \Lambda^*(x)$.

## Depends on

- [The Heston limiting function on a vertical strip](heston-limiting-function-on-a-strip.md)
- [Maximizer in the Legendre transform of the Heston limiting function](maximizer-in-the-legendre-transform-of-the-heston-function.md)

## Proof depends on

None among the pages here.

$k \mapsto -ik$ maps $Z$ onto the strip, so $F$ is holomorphic, with $F'(k) = -ix + i\Lambda'(-ik)$. At $k = ip^*(x)$, $-ik = p^*(x)$ is real and $\Lambda'(p^*(x)) = x$, so $F'(k^*(x)) = 0$.
Also $F(ip^*(x)) = p^*(x)x - \Lambda(p^*(x)) = \Lambda^*(x)$. The source calls a zero of the complex derivative of an analytic function a saddlepoint, after Bleistein and
Handelsman (1975).

## Sources

- M. Forde, A. Jacquier and R. Lee, "The small-time smile and term structure of implied volatility under the Heston model", *SIAM Journal on Financial Mathematics* 3(1):690–708, 2012, <https://doi.org/10.1137/110830241>, (6.6), Definition 6.6, (6.10), Lemma 6.7 and Remark 6.8. Read in the authors' accepted manuscript (King's College London repository).
