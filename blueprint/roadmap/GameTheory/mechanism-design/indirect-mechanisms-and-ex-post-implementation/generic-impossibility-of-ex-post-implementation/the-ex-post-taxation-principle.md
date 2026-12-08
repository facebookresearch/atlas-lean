# The ex post taxation principle

In a [two-agent two-alternative environment](two-agent-two-alternative-environments-with-multidimensional-signals.md), a choice function $\psi$ is ex post implementable if and only if, for each agent $i$ and each $s^{-i} \in S^{-i}$, there are prices $t^i_m(s^{-i}) \in \mathbb{R} \cup \{\infty\}$ for $m \in K$, with $t^i_{\psi(s)}(s^{-i})$ finite, such that

$$
\psi(s) \in \arg\max_{m \in K} \big\{v^i_m(s) - t^i_m(s^{-i})\big\} \quad \text{for every } s = (s^i, s^{-i}).
$$

## Proof sketch

Fix $i$ and $s^{-i}$. If $t^i$ makes truth-telling ex post incentive compatible, two signals of $i$ that lead to the same alternative pay the same transfer, since otherwise the one paying more would report the other; let $t^i_m(s^{-i})$ be that common transfer for an alternative $m$ that is chosen at some $(s^i, s^{-i})$ and $\infty$ otherwise, and the incentive constraints become the displayed condition. Conversely, given such prices, the transfers $t^i(s) = t^i_{\psi(s)}(s^{-i})$ make truth-telling optimal, because any report leads to some chosen alternative at its price.

## Depends on

- [Two-agent two-alternative environments with multidimensional signals](two-agent-two-alternative-environments-with-multidimensional-signals.md)

## Proof depends on

None.

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 2, Lemma 2.1 (p. 589).
