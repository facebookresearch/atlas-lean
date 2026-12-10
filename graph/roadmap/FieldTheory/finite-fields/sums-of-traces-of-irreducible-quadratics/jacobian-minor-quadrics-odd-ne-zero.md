# A nonzero Jacobian minor on the chart $z = 1$, for $q$ odd

Let
$f_1 = x_1^2 - cy_1^2 - 1$ and $f_2 = (a/2 - x_1)^2 - cy_2^2 - 1$ be the quadrics
`PoonenCurve.quadricsOdd c a` on the chart $z = 1$, in the variables $(x_1, y_1, y_2)$
(indices $0, 1, 2$). If $2 \ne 0$ in $K$ and
$c \ne 0$, then at every point with $y_1y_2 \ne 0$ the $2 \times 2$ minor

$$\det \begin{pmatrix} \partial f_1/\partial y_1 & \partial f_1/\partial y_2 \\
\partial f_2/\partial y_1 & \partial f_2/\partial y_2 \end{pmatrix}$$

of the Jacobian matrix is nonzero (in the proof it computes to $4c^2y_1y_2$).

The lemma states only that this determinant is nonzero; it does not mention curve membership,
the rank of the Jacobian matrix or smoothness, which is Poonen's geometric claim below.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "These conditions define a smooth curve $X$ in $\mathbb{A}^4$." The source leaves the Jacobian computation behind this claim to the reader.
