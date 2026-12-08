# Bilinear valuations allow nontrivial implementation only on a null set

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md) with $d^1 = d^2 = 2$, write $s^i = (s^i_k, s^i_l)$ and suppose that $v^i_k(s) = a^i_k s^i_k + b^i_k s^i_k s^{-i}_k$ and $v^i_l(s) = a^i_l s^i_l + b^i_l s^i_l s^{-i}_l$ with all coefficients $a^i_k, b^i_k, a^i_l, b^i_l$ nonzero. If a nontrivial choice function is ex post implementable, then

$$
b^i_l b^{-i}_k - b^i_k b^{-i}_l = 0,
$$

a condition that holds only on a set of Lebesgue measure zero of the eight coefficients.

## Proof sketch

With continuous relative transfers, the gradient condition says that $\nabla_{s^i}\mu^i(s)$ and $\nabla_{s^i}\mu^{-i}(s) - y$ are collinear along $I^i(\hat s)$, a line in the other agent's signal; parametrizing it and requiring the cross product to vanish identically kills the quadratic term only under the displayed condition. With a discontinuous relative transfer, the second gradient condition forces $b^i_k = b^i_l = 0$.

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)

## Proof depends on

- [Nontrivial ex post implementation forces co-directional gradients](nontrivial-ex-post-implementation-forces-co-directional-gradients.md)

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 3, Example 3.4 (p. 592); proof in Section 7.1 (p. 603).
