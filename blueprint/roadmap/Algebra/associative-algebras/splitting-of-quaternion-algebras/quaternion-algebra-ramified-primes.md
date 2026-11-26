# The ramified primes of the quaternion algebra $H_{a,b}$

For $a, b \in \mathbb{Q}^\times$, let $H_{a,b}$ be the quaternion algebra over $\mathbb{Q}$ generated
by $i$ and $j$ with $i^2 = a$, $j^2 = b$ and $ij = -ji$; it has $\mathbb{Q}$-basis $1, i, j, ij$.
The reduced trace and the reduced norm of $x = x_1 + x_2 i + x_3 j + x_4 ij$ are

$$\operatorname{trd}(x) = 2x_1, \qquad \operatorname{nrd}(x) = x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2,$$

and the same formulas, with $x_1, \dots, x_4 \in \mathbb{Q}_p$, define them on
$H_{a,b} \otimes \mathbb{Q}_p$ for a prime $p$. A prime $p$ *ramifies* in $H_{a,b}$ if
$H_{a,b} \otimes \mathbb{Q}_p$ is not isomorphic to the matrix algebra $M_2(\mathbb{Q}_p)$, and
$\Delta_{a,b}$ is the set of primes that ramify in $H_{a,b}$.

The coefficient $ab$ in the norm comes from $(ij)^2 = -i^2 j^2 = -ab$. Poonen's proof of his Lemma 2.1
uses ramification in this sense: for $p \notin \Delta_{a,b}$ the algebra $H_{a,b} \otimes \mathbb{Q}_p$ is
isomorphic to $M_2(\mathbb{Q}_p)$, and for $p \in \Delta_{a,b}$ it is the ramified quaternion algebra
over $\mathbb{Q}_p$. The polynomial of Poonen's Theorem 3.1 writes the conditions $\operatorname{nrd}(x) = 1$
and $\operatorname{trd}(x) = 2x_1$ with these formulas.

## Depends on

- [The field of p-adic numbers](../../../NumberTheory/p-adic-numbers/p-adic-numbers.md)

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: §2, p. 2
  (definitions of $H_{a,b}$ and $\Delta_{a,b}$), proof of Lemma 2.1, pp. 2–3, and Theorem 3.1, p. 4.
