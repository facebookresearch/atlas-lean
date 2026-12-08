# Two-agent two-alternative environments with multidimensional signals

There are two agents $i \in \{1, 2\}$ and two alternatives $K = \{k, l\}$. Agent $i$ observes a signal $s^i \in S^i = [0, 1]^{d^i}$, and the state is $s = (s^i, s^{-i}) \in S = S^1 \times S^2$, writing $-i$ for the other agent. Agent $i$ has a valuation $v^i_m : S \to \mathbb{R}$ for each alternative $m \in K$, continuously differentiable on a neighborhood of $S$, and quasilinear utility $v^i_m(s) - t^i$ from alternative $m$ and payment $t^i$. Two vectors $x, y$ are *co-directional* if $x = \lambda y$ for some $\lambda \ge 0$.

A deterministic choice function $\psi : S \to K$ is *ex post implementable* if there are transfer functions $t^i : S \to \mathbb{R}$ such that, for each $i$, all $s^i, \tilde s^i \in S^i$ and all $s^{-i} \in S^{-i}$, with $s = (s^i, s^{-i})$,

$$
v^i_{\psi(s)}(s) - t^i(s) \ge v^i_{\psi(\tilde s^i, s^{-i})}(s) - t^i(\tilde s^i, s^{-i});
$$

then $(\psi, t)$ is an *ex post incentive compatible mechanism*. A choice function is *trivial* if it is constant on the interior $\operatorname{int} S$, and a mechanism is nontrivial if its choice function is.

## Depends on

None.

## Proof depends on

None.

## Sources

- Philippe Jehiel, Moritz Meyer-ter-Vehn, Benny Moldovanu and William R. Zame, "The Limits of ex post Implementation", Econometrica 74(3) (2006), 585–610, doi:10.1111/j.1468-0262.2006.00675.x, Section 2 (pp. 588–589).
