# Sums of two elements of $U_q$ as points on a curve, for $q$ odd

Let $K$ be a finite field
of odd characteristic and let $c \in K$ be a non-square. Then $a \in K$ is $s + s'$ for some
$s, s' \in U_K$ if and only if there are $x_1, y_1, x_2, y_2 \in K$ with

$$x_1^2 - cy_1^2 = 1, \quad x_2^2 - cy_2^2 = 1, \quad 2x_1 + 2x_2 = a,
\quad y_1 \ne 0, \quad y_2 \ne 0.$$

This follows from the description of $U_q$ by the conic $x^2 - cy^2 = 1$
(`FiniteField.mem_tracesOfIrreducibleQuadratics_iff_of_not_isSquare`). The source's
$c \in \mathbb{F}_q^\times$ is implied by $c$ not being a square.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "So $a \in U_q + U_q$ if and only if there exist $x_1, y_1, x_2, y_2 \in \mathbb{F}_q$ satisfying $x_1^2 - cy_1^2 = 1$, $x_2^2 - cy_2^2 = 1$, $2x_1 + 2x_2 = a$, $y_1, y_2 \ne 0$."
