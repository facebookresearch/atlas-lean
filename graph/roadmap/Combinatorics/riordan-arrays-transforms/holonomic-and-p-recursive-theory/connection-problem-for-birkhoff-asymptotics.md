# Connection problem for Birkhoff asymptotic series

Given a particular solution of a linear recurrence by its initial values and a Birkhoff–Trjitzinsky fundamental set $u^{(1)},\ldots,u^{(d)}$, the **connection problem** is to determine the constants $K_1,\ldots,K_d$ in

$$
u=\sum_{j=1}^{d}K_j u^{(j)}
$$

and thereby identify the formal asymptotic series, or linear combination of series, that represents $u$.

## Remarks

The source's claims beyond the statement above. Determining the constants for a given sequence is a separate problem from constructing the solutions. Wimp and Zeilberger (p. 168) describe its theory as much less complete, and note that the values of the given solution usually do not settle it; Odlyzko (§9, p. 1138) notes that the Birkhoff–Trjitzinsky method has in general no technique for it. Wimp and Zeilberger (p. 168) also use that a combinatorial sequence is often increasing to rule out subdominant solutions. Being increasing is not enough for that, since $2^n$ increases and is subdominant to $3^n$; one needs a lower bound on the growth of the sequence that the subdominant solutions do not meet.

## Depends on

- [Analytic realization of Birkhoff–Trjitzinsky formal solutions](birkhoff-trjitzinsky-analytic-realization.md)

## Proof depends on

None.

## Sources

- J. Wimp and D. Zeilberger, "Resurrecting the asymptotics of linear recurrences," *Journal of Mathematical Analysis and Applications* 111 (1985), 162–176, §2, p. 168, <https://doi.org/10.1016/0022-247X(85)90209-4>.
- A. M. Odlyzko, "Asymptotic enumeration methods," in *Handbook of Combinatorics*, vol. 2 (1995), 1063–1229, §9, p. 1138, <https://www-users.cse.umn.edu/~odlyzko/doc/asymptotic.enum.pdf>.
