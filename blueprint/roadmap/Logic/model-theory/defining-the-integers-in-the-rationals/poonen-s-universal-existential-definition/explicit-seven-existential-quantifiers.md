# Poonen's explicit $\forall^2\exists^7$ formula for $\mathbb{Z}$ in $\mathbb{Q}$

A rational number $t$ is an integer if and only if for all $a, b \in \mathbb{Q}$ there exist
$x_1, x_2, x_3, x_4, y_2, y_3, y_4 \in \mathbb{Q}$ with

$$\begin{aligned}
&(a + x_1^2 + x_2^2 + x_3^2 + x_4^2)(b + x_1^2 + x_2^2 + x_3^2 + x_4^2) \\
&\quad \cdot \left[\left(x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 - 1\right)^2
+ \prod_{n=0}^{2309} \left((n - t - 2x_1)^2 - 4a y_2^2 - 4b y_3^2 + 4ab y_4^2 - 4\right)^2\right] = 0.
\end{aligned}$$

The left-hand side is a polynomial with integer coefficients in $t$, $a$, $b$ and the seven
variables $x_1, \dots, x_4, y_2, y_3, y_4$, so this formula proves
[Poonen's $\forall^2\exists^7$ definition of $\mathbb{Z}$ in $\mathbb{Q}$](../exists-forall-two-exists-seven-poonen.md)
(his Theorem 4.1).

Poonen's proof starts from the formula of
[Theorem 3.1](seventeen-existential-quantifiers.md): it replaces each $a_i$ and $b_i$ by $x_i$, an
idea he credits to Pace Nielsen, solves $2x_1 + 2y_1 + n - t = 0$ for $y_1$ and clears
denominators, and drops the quantifier for $n$, which takes only finitely many values. In detail,
let $t \in \mathbb{Z}$. If $a \le 0$, choose $x_1, \dots, x_4$ with
$a + x_1^2 + \dots + x_4^2 = 0$, and similarly if $b \le 0$; if $a, b > 0$, then $t \in T_{a,b}$ by
Lemma 2.7, and the bracket vanishes for suitable $x_i, y_i$. Conversely, if the formula holds for
$t$, then for all $a, b > 0$ both factors are positive, the bracket vanishes, and $t \in T_{a,b}$; so
$t \in \mathbb{Z}$ by Lemma 2.7.

## Expansion

Proof prerequisites:

- [A rational number is nonpositive exactly when four rational squares can cancel it](nonpositive-rationals-four-squares.md), for $a \le 0$ or $b \le 0$
- [Membership in $T_{a,b}$ by one equation in seven variables](membership-in-integrality-sets-by-one-equation.md), for the bracket
- [The intersection of the sets $T_{a,b}$ over positive $a, b$ is $\mathbb{Z}$](intersection-over-positive-parameters.md), Lemma 2.7

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Theorem 4.1
  and its proof, p. 4.
