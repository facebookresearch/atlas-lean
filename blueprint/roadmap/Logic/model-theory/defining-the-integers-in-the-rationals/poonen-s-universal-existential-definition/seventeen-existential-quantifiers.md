# Poonen's $\forall^2\exists^{17}$ definition of $\mathbb{Z}$ in $\mathbb{Q}$

A rational number $t$ is an integer if and only if for all $a, b \in \mathbb{Q}$ there exist
$a_1, \dots, a_4, b_1, \dots, b_4, x_1, \dots, x_4, y_1, \dots, y_4, n \in \mathbb{Q}$ with

$$\begin{aligned}
&(a + a_1^2 + a_2^2 + a_3^2 + a_4^2)(b + b_1^2 + b_2^2 + b_3^2 + b_4^2) \\
&\quad \cdot \Big[(x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 - 1)^2 + (y_1^2 - a y_2^2 - b y_3^2 + ab y_4^2 - 1)^2 \\
&\qquad + n^2 (n - 1)^2 \cdots (n - 2309)^2 + (2x_1 + 2y_1 + n - t)^2\Big] = 0.
\end{aligned}$$

This is Poonen's Theorem 3.1: a $\Pi_2^+$-formula with 2 universal quantifiers followed by 17
existential quantifiers. His proof: a factor $a + a_1^2 + \dots + a_4^2$ can vanish exactly when
$a \le 0$, so removing the two factors is equivalent to restricting $a, b$ to $\mathbb{Q}_{>0}$, and
the result follows from Lemma 2.7. In detail, for $a, b > 0$ both factors are positive, and the
bracket, a sum of squares, vanishes exactly when $x_1 + x_2 i + x_3 j + x_4 ij$ and
$y_1 + y_2 i + y_3 j + y_4 ij$ have reduced norm $1$ in $H_{a,b}$, $n \in \{0, 1, \dots, 2309\}$ and
$t = 2x_1 + 2y_1 + n$; so the formula holds at $(a, b)$ if and only if $t \in T_{a,b}$. If $a \le 0$
or $b \le 0$, a factor can be made to vanish and the formula holds at $(a, b)$ for every $t$. So the
formula defines $\bigcap_{a, b \in \mathbb{Q}_{>0}} T_{a,b} = \mathbb{Z}$.

## Proof depends on

- [A rational number is nonpositive exactly when four rational squares can cancel it](nonpositive-rationals-four-squares.md)
- [The sets $T_{a,b}$](integrality-sets.md)
- [The intersection of the sets $T_{a,b}$ over positive $a, b$ is $\mathbb{Z}$](intersection-over-positive-parameters.md), Lemma 2.7

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Theorem 3.1
  and its proof, p. 4.
