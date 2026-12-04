# Steady states and cycles of the debt-limit map

Let $f$ be the debt-limit map (14) of the [credit economy with limited commitment](../../../national-accounts-money-and-prices/monetary-and-credit-economies/endogenous-credit-cycles/credit-economy-with-limited-commitment.md), under the source's assumption $U^1_x(0, 0)h'(0) + U^1_y(0, 0) > \lambda(1 - \beta)/(\beta\pi)$. Then $f$ is continuous with $f(0) = 0$, differentiable at $0$ with $f'(0) > 1$, and $f(\phi) = A + \beta\phi$ for all $\phi \ge y^*$, where $y^* > 0$, $A = (\beta\pi/\lambda)U^1(x^*, y^*)$ and $\beta \in (0, 1)$.
A sequence $(\phi_t)_{t\ge0}$ is an *equilibrium path* if $\phi_t \ge 0$, it is bounded, and $\phi_{t-1} = f(\phi_t)$ for all $t \ge 1$. A *steady state* is a fixed point $\phi = f(\phi)$.

1. *Existence of a positive steady state* (Proposition 1). $f$ has a fixed point $\phi_s > 0$. If $f(y^*) < y^*$, every positive fixed point is below $y^*$.
2. *Credit crunches* (Proposition 2). Suppose $\phi_s$ is the only positive fixed point, and let $\tilde\phi$ maximize $f$ on $[0, \phi_s]$. Then for every $\phi_0 \in (0, \tilde\phi)$ there is an equilibrium path starting
     at $\phi_0$, strictly decreasing, with $\phi_t \to 0$.

3. *Two-period cycles* (Proposition 3). Suppose $\phi_s$ is the only positive fixed point, and $f$ is differentiable at $\phi_s$ with $f'(\phi_s) < -1$. Then there is $\phi_1 \in (0, \phi_s)$ with $f(\phi_1) > \phi_s$ and
     $f(f(\phi_1)) = \phi_1$. So $\phi_1, f(\phi_1), \phi_1, \dots$ is an equilibrium path.

4. *Binding constraint on every cycle* (Proposition 4). If $\phi_1, \dots, \phi_n \ge 0$, with $n \ge 2$, are not all equal and satisfy $f(\phi_{j+1}) = \phi_j$ for $j < n$ and $f(\phi_1) = \phi_n$, then some $\phi_j < y^*$.

*Proof.* Let $T(\phi) = f(\phi) - \phi$.

*Part 1.*

- *Sign change.* $T(0) = 0$ and $T'(0) = f'(0) - 1 > 0$, so $T > 0$ on some $(0, \epsilon)$. For $\phi \ge y^*$, $T(\phi) = A - (1-\beta)\phi \to -\infty$. By the intermediate value theorem $T$ vanishes at some $\phi_s > 0$.
- *Above $y^*$.* For $\phi \ge y^*$, $T(\phi) = T(y^*) - (1-\beta)(\phi - y^*) \le T(y^*)$. So if $T(y^*) < 0$, there is no fixed point in $[y^*, \infty)$.

*Part 2.*

- *Sign of $T$.* By part 1 and uniqueness, $T > 0$ on $(0, \phi_s)$: it is positive near $0$ and has no zero in $(0, \phi_s)$.
- *One backward step.* Fix $\phi$ with $0 < \phi < \tilde\phi$. Then $\phi < \phi_s$, so $f(\tilde\phi) \ge f(\phi) > \phi$, while $f(0) = 0 < \phi$. By the intermediate value theorem there is $\psi \in (0, \tilde\phi)$ with $f(\psi) = \phi$, and
    $\psi < f(\psi) = \phi$ because $T(\psi) > 0$.

- *The path.* Starting from $\phi_0$ and repeating gives $\tilde\phi > \phi_0 > \phi_1 > \dots > 0$ with $f(\phi_t) = \phi_{t-1}$. The limit $L \ge 0$ satisfies $f(L) = L$ by continuity, and $L < \phi_0 < \phi_s$, so $L = 0$.

*Part 3.*

- *Location of $\phi_s$.* For $\phi > y^*$, $f' = \beta > 0$, so $f'(\phi_s) < -1$ forces $\phi_s \le y^*$. If $\phi_s = y^*$, then $f(\phi) - f(\phi_s) = \beta(\phi - \phi_s)$ for $\phi > \phi_s$, again contradicting $f'(\phi_s) < -1$. So $\phi_s < y^*$.
- *Slopes of $f^2 = f \circ f$.* $(f^2)'(0) = f'(0)^2 > 1$ and $(f^2)'(\phi_s) = f'(\phi_s)^2 > 1$. So $f^2(\phi) > \phi$ just above $0$, and $f^2(\phi) < \phi$ just below $\phi_s$.
- *A fixed point of $f^2$.* By the intermediate value theorem, $f^2(\phi_1) = \phi_1$ for some $\phi_1 \in (0, \phi_s)$.
- *It is a genuine cycle.* Put $\phi_2 = f(\phi_1)$; then $\phi_2 > \phi_1$, since $T(\phi_1) > 0$. If $\phi_2 \le \phi_s$, then $\phi_2 \ne \phi_s$, because $f(\phi_s) = \phi_s \ne \phi_1$. So $\phi_2 \in (0, \phi_s)$, and $T(\phi_2) > 0$ gives
    $\phi_1 = f(\phi_2) > \phi_2$, a contradiction. Hence $\phi_2 > \phi_s$.

*Part 4.* If every $\phi_j \ge y^*$, then on the cycle $f$ acts as $g(\phi) = A + \beta\phi$. Then $\phi_1 = g^n(\phi_1)$, and $g^n$ is affine with slope $\beta^n \in (0, 1)$, so its only fixed point is the fixed point $A/(1-\beta)$
of $g$. Hence $\phi_1 = A/(1-\beta)$, and so $\phi_n = g(\phi_1) = \phi_1$. Inductively all $\phi_j$ are equal, a contradiction. $\square$

A numerical check with $f(\phi) = 3.3\phi(1-\phi)$ on $[0, 1)$ and $f(\phi) = 0.5(\phi - 1)$ for $\phi \ge 1$ finds the two-period cycle of part 3, with $\phi_1 \approx 0.479 < \phi_s \approx 0.697 < f(\phi_1) \approx 0.824$, and a strictly decreasing backward path to $0$ from $\phi_0 = 0.4$.

In the source, $f$ is the map (14), $f(\phi) = \frac{\beta\pi}{\lambda}U^1(h(\phi), \phi) + \beta\phi$ for $\phi < y^*$ and $\frac{\beta\pi}{\lambda}U^1(x^*, y^*) + \beta\phi$ otherwise. Here $\phi_t$ is the debt limit, $\pi/\lambda$ the ratio of the probability of a credit
opportunity to the arrival rate of the borrower's need for it, and $(x^*, y^*)$ the unconstrained allocation. Its assumption $U^1_x(0, 0)h'(0) + U^1_y(0, 0) > \lambda(1-\beta)/(\beta\pi)$ is $f'(0) > 1$. The paths of parts 2–4 are
bounded nonnegative solutions of (14) and so are equilibria in its Definition 1. Its sunspot equilibria (Proposition 5), the result on the sign of $\partial U^1/\partial\phi$ (Proposition 6), the parametric
Corollaries 1–3 and the search-and-bargaining version in Appendix B are not stated here. The proofs are this page's own.

## Depends on

- [Credit economy with limited commitment](../../../national-accounts-money-and-prices/monetary-and-credit-economies/endogenous-credit-cycles/credit-economy-with-limited-commitment.md)

## Proof depends on

None.

## Sources

- C. Gu, F. Mattesini, C. Monnet and R. Wright, "Endogenous credit cycles", *Journal of Political Economy* 121(5):940–965, 2013, <https://doi.org/10.1086/673472>, Section II, equations (6)–(14) and Definition 1; Section III, Propositions 1–4 (printed pp.945–951).
