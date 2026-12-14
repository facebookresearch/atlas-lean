# Creation-aware bidirectional lenses and lens composition

Let $V$ be a set of views, and enrich $V$ with a fresh placeholder element $\Omega \notin V$ representing a missing concrete view. For any $S \subseteq V$, write $S_\Omega = S \cup \{\Omega\}$.

A **well-behaved $\Omega$-lens** from $C$ to $A$ (for $C, A \subseteq V$), written $l \in C \overset{\Omega}{\rightleftharpoons} A$, is a [well-behaved lens](well-behaved-and-very-well-behaved-lenses.md) $l \in C_\Omega \rightleftharpoons A_\Omega$ satisfying the four $\Omega$-conventions, which concern all views and not only those in $C$ and $A$:

1. $l{\nearrow}\Omega = \Omega$;
2. $l{\searrow}(\Omega, c) = \Omega$ for every $c \in V_\Omega$;
3. for every $c \in V$, if $l{\nearrow} c$ is defined then $l{\nearrow} c \ne \Omega$;
4. for every $a \in V$ and $c \in V_\Omega$, if $l{\searrow}(a, c)$ is defined then $l{\searrow}(a, c) \ne \Omega$.

In 1 and 2 the equation says that the left-hand side is defined and equal to $\Omega$. For $a \in V$, if the putback $l{\searrow}(a, \Omega)$ is defined, it creates a concrete view from the abstract view $a$ when no old concrete view is available.

Write $l \in C \overset{\Omega}{\Leftrightarrow} A$ when $l$ is additionally total on $C_\Omega$ and $A_\Omega \times C_\Omega$ (that is, $l \in C_\Omega \Leftrightarrow A_\Omega$).

Given two lenses $l$ and $k$ on $V_\Omega$, their **sequential composition** $l; k$ on $V_\Omega$ is defined by

$$
(l; k){\nearrow}\Omega = \Omega, \qquad (l; k){\nearrow} c = k{\nearrow}(l{\nearrow} c) \quad (c \ne \Omega),
$$

$$
(l; k){\searrow}(\Omega, c) = \Omega, \qquad (l; k){\searrow}(a, c) = l{\searrow}\bigl(k{\searrow}(a,\, l{\nearrow} c),\, c\bigr) \quad (a \ne \Omega),
$$

with strict composition of partial functions (an expression is undefined whenever any inner evaluation is undefined).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)

## Proof depends on

None.

## Sources

- [J. N. Foster, M. B. Greenwald, J. T. Moore, B. C. Pierce and A. Schmitt, "Combinators for bidirectional tree transformations: a linguistic approach to the view-update problem", *ACM Transactions on Programming Languages and Systems* 29(3), Article 17, 2007, authors' final version](https://www.cis.upenn.edu/~bcpierce/papers/lenses-toplas-final.pdf): Section 3, "Dealing with Creation", p. 11, conventions (1)–(4) and the classes $C \overset{\Omega}{\rightleftharpoons} A$ and $C \overset{\Omega}{\Leftrightarrow} A$; Section 4, "Composition", pp. 12–13.
