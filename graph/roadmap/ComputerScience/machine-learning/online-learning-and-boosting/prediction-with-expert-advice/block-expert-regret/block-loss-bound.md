# Block regret bound with an unfinished final block

For a nonempty finite expert set,
take $K$ complete blocks of size $m>0$, followed by $d\lt m$ rounds. If the underlying
full-information policy has external regret at most $R$ on the $K$ block means, then the
repeated decisions incur expected loss at most the best fixed expert's loss on all $Km+d$
rounds plus $mR+d$. In particular no tail penalty is needed when $d=0$. No condition is
placed on what losses occur in the unfinished block.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter, assumes the block count divides the horizon for its full-information comparison. The guarantee with a separate additive charge for an unfinished block is proved here.
