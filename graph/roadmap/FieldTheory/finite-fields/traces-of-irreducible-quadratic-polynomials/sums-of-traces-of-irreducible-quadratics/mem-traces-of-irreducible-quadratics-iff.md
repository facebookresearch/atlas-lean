# $U_q$ by the conic $x^2 - cy^2 = 1$, for $q$ odd

Let $K$ be a finite field of odd
characteristic and let $c \in K$ be a non-square. Then $s \in K$ lies in $U_K$, that is,
$x^2 - sx + 1$ is irreducible in $K[x]$, if and only if $s = 2x$ for some $x, y \in K$ with
$x^2 - cy^2 = 1$ and $y \ne 0$.

The proof uses the discriminant: $x^2 - sx + 1$ has a root exactly when $s^2 - 4$ is a square, and
for a non-square $s^2 - 4$ the product $c(s^2 - 4)$ of two non-squares is a square
(the quadratic character `quadraticChar K` is multiplicative), which gives $s^2 - 4 = cv^2$ and the
point $(s/2, v/2)$. The source reaches the same description through traces and norms of
$\mathbb{F}_{q^2} = \mathbb{F}_q(\sqrt c)$. The source's $c \in \mathbb{F}_q^\times$ is implied by
$c$ not being a square.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "Suppose that $q$ is odd. Write $\mathbb{F}_{q^2} = \mathbb{F}_q(\sqrt c)$ with $c \in \mathbb{F}_q^\times - \mathbb{F}_q^{\times 2}$. Then $U_q = \{2x : x \in \mathbb{F}_q, y \in \mathbb{F}_q^\times, \text{ and } x^2 - cy^2 = 1\}$", with $U_q$ as in §2, p. 2.
