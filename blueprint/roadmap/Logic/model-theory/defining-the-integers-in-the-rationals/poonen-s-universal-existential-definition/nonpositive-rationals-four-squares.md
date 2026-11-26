# A rational number is nonpositive exactly when four rational squares can cancel it

For $a \in \mathbb{Q}$, there exist $a_1, a_2, a_3, a_4 \in \mathbb{Q}$ with
$a + a_1^2 + a_2^2 + a_3^2 + a_4^2 = 0$ if and only if $a \le 0$.

If $a > 0$, the left-hand side is at least $a > 0$. If $a \le 0$, write $-a = m/n$ with integers
$m \ge 0$ and $n \ge 1$; by Lagrange's four-square theorem $mn = k_1^2 + k_2^2 + k_3^2 + k_4^2$ with
$k_i \in \mathbb{N}$, so $-a = mn/n^2 = \sum_i (k_i/n)^2$.

## Proof depends on

- [Lagrange's four-square theorem](../../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: proof of
  Theorem 3.1, p. 4, which states this.
