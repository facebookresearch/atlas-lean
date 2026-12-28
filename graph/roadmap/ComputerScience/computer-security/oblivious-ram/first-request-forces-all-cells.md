# Serving every possible first request forces every cell to be probed

In the balls-and-bins game with $m$ balls and holding capacity $b$, fix a probe trace $v$ of finite length $q$. Suppose that for each $i\in[m]$ there is a legal play with trace $v$ in which the player holds ball $i$ immediately after at least one action. Then every cell index in $[m]$ occurs in $v$, so $q\ge m$.

## Depends on

- [Legal plays and probe traces in the balls-and-bins game](balls-and-bins-plays.md)

## Proof depends on

None.

## Sources

- O. Goldreich and R. Ostrovsky, "Software Protection and Simulation on Oblivious RAMs", Journal of the ACM 43(3):431–473 (1996), doi:10.1145/233551.233553, Section 6, proof of Theorem 6, first-round lower bound, authors' copy pp. 38–39.
