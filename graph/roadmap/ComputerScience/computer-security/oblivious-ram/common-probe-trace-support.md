# Every positive-probability probe trace has a successful completion for every request

In the balls-and-bins game with $m$ balls and holding capacity $b$, fix an integer $t$ with $1\le t\le m$. For each request sequence $r\in[m]^t$, let $A_r$ be the designated set of finite legal plays that count as serving $r$, and let $\mu_r$ be a probability distribution on finite legal plays. Suppose $\mu_r(A_r)=1$ for every $r$ and the distribution of the probe trace under $\mu_r$ is the same for all $r$. If a trace $v$ has positive probability under this common distribution, then for every $r\in[m]^t$ there is a play in $A_r$ with probe trace $v$.

## Depends on

- [Legal plays and probe traces in the balls-and-bins game](balls-and-bins-plays.md)

## Proof depends on

None.

## Sources

- O. Goldreich and R. Ostrovsky, "Software Protection and Simulation on Oblivious RAMs", Journal of the ACM 43(3):431–473 (1996), doi:10.1145/233551.233553, Section 6, proof of Theorem 6, authors' copy p. 39.
