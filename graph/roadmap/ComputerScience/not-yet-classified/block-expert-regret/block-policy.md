# Causal block policy for expert advice

For $m>0$, repeat the full-information policy's
mixed decision throughout each block of $m$ rounds. Its input consists of averaged loss vectors
from strictly earlier blocks. Even partway through a block, no observations from that block are
passed to the underlying policy.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter, holds the full-information procedure's action distribution fixed over a block. The map on strict prefixes, defined at every round whether or not the last block finishes, is given here.
