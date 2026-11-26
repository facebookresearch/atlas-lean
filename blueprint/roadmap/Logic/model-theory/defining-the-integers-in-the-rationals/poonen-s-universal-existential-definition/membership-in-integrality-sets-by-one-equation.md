# Membership in $T_{a,b}$ by one equation in seven variables

Let $a, b \in \mathbb{Q}^\times$ and $t \in \mathbb{Q}$. Then $t \in T_{a,b}$ if and only if there
exist $x_1, x_2, x_3, x_4, y_2, y_3, y_4 \in \mathbb{Q}$ with

$$\left(x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 - 1\right)^2
+ \prod_{n=0}^{2309} \left((n - t - 2x_1)^2 - 4a y_2^2 - 4b y_3^2 + 4ab y_4^2 - 4\right)^2 = 0.$$

This is the bracket of the formula in Poonen's proof of Theorem 4.1, obtained by solving
$2x_1 + 2y_1 + n - t = 0$ for $y_1$, clearing denominators, and dropping the quantifier for $n$,
which takes only finitely many values. A sum of two squares of rationals vanishes exactly when both
do, and a product exactly when a factor does. Solving $2x_1 + 2y_1 + n - t = 0$ gives
$2y_1 = t - n - 2x_1$, whose square is $(n - t + 2x_1)^2$; the printed factor $(n - t - 2x_1)^2$
corresponds to $2y_1 = n - t - 2x_1$. Both forms define $T_{a,b}$, as $S_{a,b} = -S_{a,b}$: if the
equation holds, then $x = x_1 + x_2 i + x_3 j + x_4 ij$ and $y = y_1 + y_2 i + y_3 j + y_4 ij$ with
$2y_1 = n - t - 2x_1$ have reduced norm $1$ for some $n \in \{0, \dots, 2309\}$, and
$t = (-2x_1) + (-2y_1) + n \in T_{a,b}$; conversely, if $t = s + s' + n$ with $s, s' \in S_{a,b}$,
take $x$ of reduced norm $1$ with trace $-s$ and $y_2, y_3, y_4$ from an element of reduced norm $1$
with trace $s'$, so that $(n - t - 2x_1)^2 = s'^2$ and the $n$-th factor vanishes.

## Depends on

- [The sets $T_{a,b}$](integrality-sets.md)

## Proof depends on

- [The reduced-trace sets $S_{a,b}$](reduced-trace-sets.md), for $S_{a,b} = -S_{a,b}$

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: proof of
  Theorem 4.1, p. 4.
