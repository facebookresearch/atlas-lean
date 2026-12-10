# Sums of two elements of $U_q$ as points on a curve, for $q$ even

Let $K$ be a finite field
of characteristic $2$ and let $c \in K$ be such that $x^2 + x + c$ is irreducible in $K[x]$. Then
$a \in K$ is $s + s'$ for some $s, s' \in U_K$ if and only if there are
$x_1, y_1, x_2, y_2 \in K$ with

$$x_1^2 + x_1y_1 + cy_1^2 = 1, \quad x_2^2 + x_2y_2 + cy_2^2 = 1, \quad y_1 + y_2 = a,
\quad y_1 \ne 0, \quad y_2 \ne 0.$$

This follows from the description of $U_q$ by the conic $x^2 + xy + cy^2 = 1$
(`FiniteField.mem_tracesOfIrreducibleQuadratics_iff_of_irreducible`).

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If instead $q$ is even, $\mathbb{F}_{q^2} = \mathbb{F}_q(\gamma)$ where $\gamma^2 + \gamma + c = 0$ for some $c \in \mathbb{F}_q$, and we seek an $\mathbb{F}_q$-point on the curve $X$ defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$, $x_2^2 + x_2y_2 + cy_2^2 = 1$, $y_1 + y_2 = a$, $y_1, y_2 \ne 0$."
