# Pebbling on the triangle: a reply that brings every pile below the bound

Let $k$ be a
natural number and consider the $(k+1:k)$-pebbling game on the complete graph $K_3$, where a
move removes $k+1$ pebbles from one vertex and adds $k$ pebbles to another. Let $\ell$ be a
natural number, and let $a$ be a position with $6k - 2\ell$ pebbles in total in which every pile
has at most $3k - \ell$ pebbles. Then for every position $b$ reachable from $a$ by one move there
is a position $c$ reachable from $b$ by one move in which every pile has at most $3k - \ell - 1$
pebbles. The source assumes $k \ge 1$, $\ell \le 2k - 1$ and a pile of at least $k + 1$ pebbles. A
first move needs such a pile, and that pile together with the two bounds on $a$ (with truncated
subtraction) forces $k \ge 1$ and $\ell \le 2k - 1$; when $a$ has no move the statement is
vacuous. So these hypotheses are derived here.

## Sources

- Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial Two-player Pebbling Games on $K_3$ and $C_4$*, Journal of Integer Sequences 27 (2024), Article 24.5.8, Lemma 7.
