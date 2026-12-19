# For even $q \ge 23$ Poonen's curve has a rational point

Let $K$ be a finite field of
characteristic $2$ with at least $23$ elements, let $c \in K$ with $x^2 + x + c$ irreducible in
$K[x]$, and let $a \in K$. Then there are $x_1, y_1, x_2, y_2 \in K$ with
$x_1^2 + x_1 y_1 + c y_1^2 = 1$, $x_2^2 + x_2 y_2 + c y_2^2 = 1$, $y_1 + y_2 = a$, $y_1 \ne 0$ and
$y_2 \ne 0$. Poonen states this for $a \in \mathbb{F}_q^\times$; it holds for every $a$, so
$a \ne 0$ is not assumed.

This is `FiniteField.tracesOfIrreducibleQuadratics_add_self_of_twentyThree_le_card` read through
`FiniteField.mem_add_tracesOfIrreducibleQuadratics_iff_of_irreducible`.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "For any $q \ge 23$, the Hasse bound yields $\#X(\mathbb{F}_q) \ge (q + 1 - 2\sqrt q) - 12 > 0$, so $a \in U_q + U_q$."
