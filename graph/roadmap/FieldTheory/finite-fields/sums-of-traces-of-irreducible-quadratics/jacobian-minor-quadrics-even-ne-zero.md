# A nonzero Jacobian minor on the chart $z = 1$, for $q$ even

Let
$f_1 = x_1^2 + x_1y_1 + cy_1^2 + 1$ and $f_2 = x_2^2 + x_2(a + y_1) + c(a + y_1)^2 + 1$ be the
quadrics `PoonenCurve.quadricsEven c a` on the chart $z = 1$, in the variables $(x_1, x_2, y_1)$
(indices $0, 1, 2$). In characteristic $2$, at every point with $y_1y_2 \ne 0$, where
$y_2 = a + y_1$, the $2 \times 2$ minor

$$\det \begin{pmatrix} \partial f_1/\partial x_1 & \partial f_1/\partial x_2 \\
\partial f_2/\partial x_1 & \partial f_2/\partial x_2 \end{pmatrix}$$

of the Jacobian matrix is nonzero (in the proof it computes to $y_1(a + y_1)$).

The lemma states only that this determinant is nonzero; it does not mention curve membership,
the rank of the Jacobian matrix or smoothness, which is Poonen's geometric claim below.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "The geometric properties of $X$ are the same as in the odd $q$ case", among them that $X$ is smooth. The source leaves the Jacobian computation behind this claim to the reader.
