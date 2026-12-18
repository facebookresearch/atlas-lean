# Bridge series from a constant term

For weighted finite-jump walks, the series for unrestricted walks with length marked by $z$ and terminal height by $u$ is $(1-zS(u))^{-1}$, expanded in $z$ with Laurent polynomials in $u$ as coefficients. Consequently $B(z)=\sum_{n\ge0}B_n z^n=[u^0](1-zS(u))^{-1}$. For fixed $r>0$ and sufficiently small $|z|$, this gives $B(z)=(2\pi i)^{-1}\int_{|u|=r}(1-zS(u))^{-1}\,du/u$, with the circle taken counterclockwise.

## Depends on

- [Weighted walks with a finite jump set](weighted-finite-jump-walks.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../../Analysis/sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.8.1, (85)–(86), printed p. 507. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
