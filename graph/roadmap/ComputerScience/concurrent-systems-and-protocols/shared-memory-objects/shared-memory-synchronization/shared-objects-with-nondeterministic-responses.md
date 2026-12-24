# Shared objects with nondeterministic responses

A shared object type has a set $Q$ of states, a set $A$ of operations, a set $R$ of responses and a sequential specification $\delta \subseteq Q \times A \times R \times Q$. An object in state $q$ on which a process performs $a$ can return $r$ and move to $q'$ exactly when $(q,a,r,q') \in \delta$.

Lo and Hadzilacos require at least one possible pair $(r,q')$ for each $(q,a)$, and at most one next state $q'$ for each $(q,a,r)$. The type is *nondeterministic* if some $(q,a)$ admits more than one pair, and *deterministic* otherwise. An instance of the type has its own state.

## Depends on

- [Prefix-closed and total sequential specifications](../sequential-specifications-of-objects.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §2.1, p. 5.
