# Only trivial choice functions are generically ex post implementable

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md) with $d^1 \ge 2$ and $d^2 \ge 2$, fix an integer $r > (2d^1 + 1)/(d^1 - 1)$, set $d = d^1 + d^2$ and $p = dr + 2d^1 + 1 - 2d^1 r$.

1. There is a [residual](residual-and-finitely-prevalent-sets-of-relative-valuations.md) set $\mathcal G^1 \subseteq \mathcal H^1$ such that whenever the relative valuations $(\mu^1, \mu^2)$ lie in $\mathcal G^1$, only trivial choice functions are ex post implementable.
2. If $p \ge 0$, there is a residual and finitely prevalent set $\mathcal G^{p+1} \subseteq \mathcal H^{p+1}$ such that whenever $(\mu^1, \mu^2)$ lies in $\mathcal G^{p+1}$, only trivial choice functions are ex post implementable. The page assumes $p \ge 0$ in item 2; the source's Theorem 4.2(ii) states it without this condition.

## Proof sketch

Ex post implementability depends on the valuations only through the relative valuations. A nontrivial ex post incentive compatible mechanism with continuous relative transfers yields, by [the shared indifference set](agents-share-the-indifference-set-of-an-ex-post-implementable-choice-function.md) and [the gradient conditions](nontrivial-ex-post-implementation-forces-co-directional-gradients.md), a point $\hat s$ and a vector $y$ satisfying the first condition on $\tilde I^i(\hat s) = I^i(\hat s)$, and one with a discontinuous relative transfer yields the second; [generic relative valuations](generic-relative-valuations-violate-the-gradient-conditions.md) satisfy neither.

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)
- [Relative valuations and indifference sets](relative-valuations-and-indifference-sets.md)
- [Residual and finitely prevalent sets of relative valuations](residual-and-finitely-prevalent-sets-of-relative-valuations.md)

## Proof depends on

- [Agents share the indifference set of an ex post implementable choice function](agents-share-the-indifference-set-of-an-ex-post-implementable-choice-function.md)
- [Nontrivial ex post implementation forces co-directional gradients](nontrivial-ex-post-implementation-forces-co-directional-gradients.md)
- [Generic relative valuations violate the gradient conditions](generic-relative-valuations-violate-the-gradient-conditions.md)

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 4, Theorem 4.2 and its proof (pp. 593–594).
