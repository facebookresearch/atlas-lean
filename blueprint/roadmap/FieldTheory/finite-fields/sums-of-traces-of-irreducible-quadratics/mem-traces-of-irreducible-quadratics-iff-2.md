# $U_q$ by the conic $x^2 + xy + cy^2 = 1$, for $q$ even

Let $K$ be a finite field of
characteristic $2$ and let $c \in K$ be such that $x^2 + x + c$ is irreducible in $K[x]$. Then
$s \in K$ lies in $U_K$, that is, $x^2 - sx + 1$ is irreducible in $K[x]$, if and only if $s = y$
for some $x, y \in K$ with $x^2 + xy + cy^2 = 1$ and $y \ne 0$.

The proof: a root $r$ of $x^2 - yx + 1$ would make $(r + x)/y$ a root of $x^2 + x + c$. Conversely,
let $\gamma$ be a root of $x^2 + x + c$ in $L = K[x]/(x^2 + x + c)$, a field of degree $2$ over $K$.
If $x^2 - sx + 1$ is irreducible, it has a root $\beta = x + y\gamma \in L$, as
$K[x]/(x^2 - sx + 1)$ embeds in $L$ (`FiniteField.nonempty_algHom_of_finrank_dvd`). Comparing
coefficients of $1$ and $\gamma$ in $\beta^2 - s\beta + 1 = 0$, with $\gamma^2 = \gamma + c$, gives
$y = s$ and $x^2 + xs + cs^2 = 1$. The source reaches the same description through traces and norms
of $\mathbb{F}_{q^2} = \mathbb{F}_q(\gamma)$.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If instead $q$ is even, $\mathbb{F}_{q^2} = \mathbb{F}_q(\gamma)$ where $\gamma^2 + \gamma + c = 0$ for some $c \in \mathbb{F}_q$, and we seek an $\mathbb{F}_q$-point on the curve $X$ defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$, $x_2^2 + x_2y_2 + cy_2^2 = 1$, $y_1 + y_2 = a$, $y_1, y_2 \ne 0$."
