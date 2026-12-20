# Price paths as the price gap is relaxed

In [discrimination with a bounded price difference](price-difference-constrained-discrimination.md), with the interval
$J$, the profit functions $\pi_w$, $\pi_s$ of the weak and strong markets, the discriminatory prices $p_w^* < p_s^*$, the
uniform price $\bar p$ and $r^* = p_s^* - p_w^*$, write the first-order condition of the problem when the constraint
$p_s - p_w \le r$ binds as

$$F(r, x) = \pi_w'(x) + \pi_s'(x + r) = 0 .$$

Then:

- for every $r \in [0, r^*)$ there is exactly one $x \in [p_w^*, p_s^*]$ with $x + r \in J$ and $F(r, x) = 0$; call it
    $p_w(r)$ and put $p_s(r) = p_w(r) + r$. Then $p_w(0) = p_s(0) = \bar p$, and for $r \in (0, r^*)$

    $$p_w^* < p_w(r) < \bar p < p_s(r) < p_s^* ;$$

- $p_w$ is differentiable at every $r \in (0, r^*)$, and with $\pi_w''$ evaluated at $p_w(r)$ and $\pi_s''$ at $p_s(r)$,

    $$p_w'(r) = \frac{-\pi_s''}{\pi_w'' + \pi_s''} < 0, \qquad p_s'(r) = \frac{\pi_w''}{\pi_w'' + \pi_s''} > 0 .$$

As more discrimination is allowed, the weak market's price falls and the strong market's price rises. Only the
twice-differentiable demands and $\pi_k'' < 0$ on $J$ of the model are used; no continuity of $q_k''$ is needed.

Each $\pi_k'(x) = q_k(x) + (x - c)\,q_k'(x)$ is differentiable on $J$ with derivative $\pi_k'' < 0$, so each $\pi_k'$ is
continuous and strictly decreasing on $J$, and $F$ is strictly decreasing in $x$ and in $r$. **Existence and the bounds.**
For $r = 0$ the root is $\bar p$, the unique zero of $\pi_w' + \pi_s'$. For $r \in (0, r^*)$, put $a = \max(p_w^*, \bar p - r)$
and $b = \min(\bar p, p_s^* - r)$; for $x \in [a, b]$ both $x$ and $x + r$ lie in $[p_w^*, p_s^*] \subseteq J$. At $a$,
$F(r, a) > 0$: if $a = p_w^*$, then $F(r, a) = \pi_s'(p_w^* + r) > \pi_s'(p_s^*) = 0$; otherwise

$$F(r, a) = \pi_w'(\bar p - r) + \pi_s'(\bar p) > \pi_w'(\bar p) + \pi_s'(\bar p) = 0.$$

At $b$, $F(r, b) < 0$ in the same way,
so the intermediate value theorem gives a root, which is unique because $F(r, \cdot)$ is strictly decreasing. A root $x$
with $x \ge \bar p$ would give $F(r, x) < \pi_w'(\bar p) + \pi_s'(\bar p) = 0$, and one with $x + r \le \bar p$ would give
$F(r, x) > 0$; with $\pi_w'(x) = -\pi_s'(x + r)$ and $x > p_w^*$ this yields the chain of inequalities. **Continuity.** For
$\varepsilon > 0$ small, $F(r, p_w(r) - \varepsilon) > 0 > F(r, p_w(r) + \varepsilon)$, and $F$ is continuous in $r$, so the
same strict inequalities hold at $r'$ near $r$, and then $|p_w(r') - p_w(r)| < \varepsilon$. **Derivative.** $F$ is
differentiable at $(r, p_w(r))$, being a sum of differentiable functions of $x$ and of $x + r$, with partial derivatives
$F_x = \pi_w'' + \pi_s'' < 0$ and $F_r = \pi_s''$. With $\Delta = p_w(r + h) - p_w(r) \to 0$,

$$0 = F(r + h, p_w(r + h)) - F(r, p_w(r)) = F_r\,h + F_x\,\Delta + o(|h| + |\Delta|);$$

since $F_x \ne 0$ this gives
$\Delta = O(|h|)$ and then $\Delta / h \to -F_r / F_x$, which is the formula for $p_w'(r)$, and $p_s' = 1 + p_w'$.

## Depends on

- [Discrimination with a bounded price difference](price-difference-constrained-discrimination.md)
- [The uniform price lies between the discriminatory prices](uniform-price-between-discriminatory-prices.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)

## Sources

- I. Aguirre, S. Cowan and J. Vickers, "Monopoly price discrimination and demand curvature", *American Economic Review* 100(4):1601–1615, 2010, <https://doi.org/10.1257/aer.100.4.1601>, Section I (the assumption
  $\pi''(p) = 2q' + (p - c)q'' < 0$) and Section II, equation (1) (with the constraint binding, the first-order condition
  $\pi_w'(p_w) + \pi_s'(p_w + r) = 0$, $p_w'(r) = -\pi_s''/(\pi_w'' + \pi_s'') < 0$ and $p_s'(r) = \pi_w''/(\pi_w'' + \pi_s'') > 0$;
  "as $r$ rises … the price in the weak market falls and that in the strong market rises"). The source takes the path
  as given; its existence, uniqueness, bounds and differentiability are proved on this page. That $(p_w(r), p_s(r))$ is
  the solution of the constrained problem is not stated here.
  Checked against the authors' accepted manuscript (Oxford University Research Archive); proposition and equation
  numbering as there.
