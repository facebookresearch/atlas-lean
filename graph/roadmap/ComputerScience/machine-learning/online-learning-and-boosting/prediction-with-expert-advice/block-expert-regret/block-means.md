# Mean loss on each complete block

For a positive block length $m$, a stream of
unit-interval loss vectors is compressed by averaging each expert's losses over the $m$ original
rounds of each block. This operation uses the losses only after that block has ended.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter, defines each loss component of a full-information block by its average. The stream indexed from zero for any positive block length is defined here.
