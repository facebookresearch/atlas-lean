# Regret bound for the cyclic expert policy

For $n>0$ labelled actions, at zero-based time $t$ choose action $t\bmod n$, regardless of
previous observations. For any horizon $T$ and any full loss vectors with entries in $[0,1]$,
the total loss of this policy minus the least total loss of one fixed action is at most
$T-\lfloor T/n\rfloor$.

## Remarks

The bound is attained: [the deterministic experts lower bound](../deterministic-experts-lower-bound.md) gives a binary loss sequence on which the cyclic policy has regret $T-\lfloor T/n\rfloor$.

## Sources

- Blum and Mansour, [*Learning, Regret Minimization, and Equilibria*](http://www.cs.cmu.edu/~avrim/ML10/regret-chapter.pdf), *Algorithmic Game Theory* (2007), Chapter 4, Theorem 4.3, p. 10 of the author-hosted chapter, states the adversarial lower bound for deterministic expert choice. The matching upper bound for the cyclic policy on arbitrary unit-interval losses is proved here.
