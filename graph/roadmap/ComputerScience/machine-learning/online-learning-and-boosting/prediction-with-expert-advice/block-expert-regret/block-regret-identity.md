# External regret scales exactly with the block length

Fix a nonempty finite expert set,
a full-information policy, $K$ complete blocks of length $m>0$ and losses in $[0,1]$. The
physical-round expected loss and best fixed expert loss each equal $m$ times their respective
values for the policy run on the $K$ block averages. Hence external regret scales by exactly $m$.
The identities also hold when there are no rounds.

## Sources

- A. Blum and Y. Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, §4.6, pp. 22–23 of the author-hosted chapter, derives the full-information loss identity and the block-length regret bound assuming equally sized complete blocks. The exact identity between the two regret quantities, including zero blocks, is verified here; this is not a bandit-feedback guarantee.
