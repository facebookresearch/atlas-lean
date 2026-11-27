# Every element of a finite field with more than 11 elements is a sum of two elements of $U_q$

For every prime power $q$, the set $U_q$ of $s \in \mathbb{F}_q$ with $x^2 - sx + 1$ irreducible in
$\mathbb{F}_q[x]$ is nonempty. If $q > 11$, then $U_q + U_q = \mathbb{F}_q$.

This is Poonen's Lemma 2.3. His proof: $U_q$ is the set of traces $\operatorname{Tr}(\beta)$ of the
elements $\beta \in \mathbb{F}_{q^2} \setminus \mathbb{F}_q$ of norm $N(\beta) = 1$, for the trace
and norm of $\mathbb{F}_{q^2}/\mathbb{F}_q$. As $\mathbb{F}_{q^2}$ contains $q + 1$ elements of norm
$1$, $U_q$ is nonempty. Also $-U_q = U_q$, so $0 \in U_q + U_q$. Let $a \in \mathbb{F}_q^\times$ with
$q > 11$. If $q$ is odd, write $\mathbb{F}_{q^2} = \mathbb{F}_q(\sqrt{c})$ with
$c \in \mathbb{F}_q^\times \setminus \mathbb{F}_q^{\times 2}$; then
$a \in U_q + U_q$ if and only if there are $x_1, y_1, x_2, y_2 \in \mathbb{F}_q$ with
$x_1^2 - c y_1^2 = 1$, $x_2^2 - c y_2^2 = 1$, $2x_1 + 2x_2 = a$ and $y_1, y_2 \neq 0$. These
conditions define a smooth curve $X \subseteq \mathbb{A}^4$. Its projective closure $\overline{X}$
is a geometrically integral intersection of two quadrics in $\mathbb{P}^3$, and $X$ is
$\overline{X}$ less at most $12$ punctures, its intersections with the hyperplanes $y_1 = 0$,
$y_2 = 0$ and the one at infinity. If $q$ is even, write
$\mathbb{F}_{q^2} = \mathbb{F}_q(\gamma)$ with $\gamma^2 + \gamma + c = 0$ for some
$c \in \mathbb{F}_q$, and use the curve $x_1^2 + x_1 y_1 + c y_1^2 = 1$,
$x_2^2 + x_2 y_2 + c y_2^2 = 1$, $y_1 + y_2 = a$, $y_1, y_2 \neq 0$, which has the same geometric
properties. For $q \ge 23$ the Hasse bound gives $\#X(\mathbb{F}_q) \ge (q + 1 - 2\sqrt{q}) - 12 > 0$,
and for $11 < q < 23$, that is $q \in \{13, 16, 17, 19\}$, $U_q + U_q = \mathbb{F}_q$ is checked by
exhaustion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the description of $U_q$ by traces of norm-one elements of $\mathbb{F}_{q^2}$;
- the geometry of $X$ in odd and in even characteristic that the Hasse bound needs: its projective
  closure, its geometric integrality, its genus and the at most $12$ punctures;
- the resulting lower bound on $\#X(\mathbb{F}_q)$;
- the finite check for $q \in \{13, 16, 17, 19\}$.

Each page states its result precisely, with its locator in a source it cites.

## Depends on

- [The set $U_q$ of traces of irreducible quadratics $x^2 - sx + 1$](traces-of-irreducible-quadratics.md)

## Proof depends on

- [Hasse bound](../../AlgebraicGeometry/elliptic-curves/hasse-bound/hasse-bound.md), the bound for elliptic curves over $\mathbb{F}_q$ from which the point count of $X$ in the expansion follows

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682: Lemma 2.3 and its proof, read in the
  author's version of June 3, 2008, <https://math.mit.edu/~poonen/papers/ae.dvi.gz>, p. 3. The
  author's revision of April 15, 2019 changes details of this proof; this page does not use it.
