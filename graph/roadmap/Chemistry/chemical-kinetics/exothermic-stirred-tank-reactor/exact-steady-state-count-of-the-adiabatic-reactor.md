# Exact steady-state count and turning points of the dimensionless adiabatic reactor

Let $a \in \mathbb{R}$, $b > 0$, and $\beta \ge 0$, and consider steady states $(c, T) \in \mathbb{R} \times (0, \infty)$
of the [dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md), where $k(T) = e^{a - b/T}$
and

$$g_\beta(T) = 1 + \beta\,\frac{k(T)}{1 + k(T)} - T.$$

1. **Uniqueness up to the exact threshold ($\beta b \le 4(1 + \beta)$).** If $\beta = 0$, or if $\beta > 0$ and
   $\beta b \le 4(1 + \beta)$, then for every $a \in \mathbb{R}$ there is a unique steady state $(c^*, T^*)$ with
   $T^* > 0$. When $\beta = 0$, $(c^*, T^*) = \big((1 + e^{a - b})^{-1},\, 1\big)$ with $g_0'(1) = -1 < 0$. When
   $\beta > 0$, $T^* \in (1, 1 + \beta)$ and $g_\beta'(T^*) < 0$, except in the boundary case $\beta b = 4(1 + \beta)$
   at the single cusp parameter $a = F(T_v)$, where $T^* = T_v := 2(1 + \beta)/(2 + \beta)$ and $g_\beta'(T_v) = 0$
   for $F(T) := b/T + \ln\!\big((T - 1)/(1 + \beta - T)\big)$.

2. **Exact multiplicity classification ($\beta b > 4(1 + \beta)$).** Suppose $\beta > 0$ and $\beta b > 4(1 + \beta)$.
   Then $(b + \beta)T^2 - b(\beta + 2)T + b(\beta + 1)$ has two distinct roots

    $$1 < T_- < T_+ < 1 + \beta, \qquad T_\pm = \frac{b(\beta + 2) \pm \sqrt{b\beta\,\big(b\beta - 4(1 + \beta)\big)}}{2\,(b + \beta)},$$

    and the corresponding critical log-prefactors $a_+ := F(T_+)$ and $a_- := F(T_-)$ satisfy $a_+ < a_-$. As $a$ varies
    over $\mathbb{R}$, the number of steady states with $T > 0$ is:

    - one if $a < a_+$ (with $T^* \in (1, T_-)$) or $a > a_-$ (with $T^* \in (T_+, 1 + \beta)$), satisfying $g_\beta'(T^*) < 0$;
    - two if $a = a_+$ (at $T_+$ with $g_\beta'(T_+) = 0$ and in $(1, T_-)$ with $g_\beta' < 0$) or $a = a_-$ (at $T_-$ with $g_\beta'(T_-) = 0$ and in $(T_+, 1 + \beta)$ with $g_\beta' < 0$);
    - three if $a_+ < a < a_-$, with temperatures $1 < T_1 < T_- < T_2 < T_+ < T_3 < 1 + \beta$ satisfying $g_\beta'(T_1) < 0$, $g_\beta'(T_2) > 0$, and $g_\beta'(T_3) < 0$.

## Depends on

- [Steady states and an energy invariant of the dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md)
- [Is Steady State](is-steady-state.md)

## Proof depends on

- [Unique steady state of the adiabatic reactor when β b < 4](unique-steady-state-of-the-adiabatic-reactor.md)

## Expansion

Rewrite $g_\beta(T) = 0$ on $(1, 1 + \beta)$ as $a = F(T)$ and analyze the sign of $F'(T)$ via the quadratic numerator
$(b + \beta)T^2 - b(\beta + 2)T + b(\beta + 1)$ together with the root identity
$g_\beta'(T) = -(T - 1)(1 + \beta - T)F'(T)/\beta$.

## Remarks

This sharpens the sufficient uniqueness condition $\beta b < 4$ of
[Unique steady state of the adiabatic reactor when β b < 4](unique-steady-state-of-the-adiabatic-reactor.md) to the
exact threshold $\beta b \le 4(1 + \beta)$ for all $a \in \mathbb{R}$.

## Sources

- Derived here from the steady-state equation of [Steady states and an energy invariant of the dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md), whose balances follow J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/>, Section 6.3.1, pp. 288–289.
- Background on adiabatic CSTR multiplicity diagrams: A. Uppal, W. H. Ray and A. B. Poore, On the dynamic behavior of continuous stirred tank reactors, *Chemical Engineering Science* 29 (1974) 967–985 (not read; unverified).
