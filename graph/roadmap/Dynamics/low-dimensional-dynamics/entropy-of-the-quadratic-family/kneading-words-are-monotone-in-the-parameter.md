# Kneading words of the quadratic family are monotone in the parameter

For $0<a\le2$ let $Q_a(x)=1-ax^2$, a map of $[-1,1]$ into itself. Give a real number the letter $L$ if it is negative, $C$ if it is $0$, and $R$ if it is positive. For $x\in[-1,1]$ and $m\ge1$ let the *word* $I_{a,m}(x)$ be the list of the letters of $x,Q_a(x),Q_a^2(x),\dots$, which stops after the first $C$ and after $m$ letters at the latest.

Order the words that arise in this way for a fixed $m$, for all $a$ and $x$, as follows. For two different words let $k$ be the first place at which they differ, and let $r$ be the number of letters $R$ before this place, where they agree. With $L<C<R$, the word with the smaller letter at the place $k$ is the smaller word if $r$ is even, and the larger word if $r$ is odd. Write $\preceq$ for this order.

1. $\preceq$ is a total order, and $x<y$ implies $I_{a,m}(x)\preceq I_{a,m}(y)$.
2. Let $K_m(a)=I_{a,m}(1)$ be the word of the critical value $1=Q_a(0)$. If $0<a\le b\le2$, then $K_m(a)\preceq K_m(b)$ for every $m\ge1$.

## Depends on

None.

## Proof depends on

- [Parameter derivative of the quadratic family at a periodic critical point](parameter-derivative-at-a-periodic-critical-point.md), for item 2

## Expansion

Compare the order and the statement with the kneading theory in the cited article.

## Sources

- J. Milnor and W. Thurston, *On iterated maps of the interval*, in: Dynamical Systems, Lecture Notes in Mathematics 1342, Springer, 1988, 465–563 (not read; unverified): background, for the monotonicity of the entropy in the quadratic family.
The statement in this form and its proof are derived here.
