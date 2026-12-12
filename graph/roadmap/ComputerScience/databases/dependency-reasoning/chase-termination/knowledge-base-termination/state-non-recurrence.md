# Non-recurrence through a designated machine state

Let $M$ be a nondeterministic Turing machine with initial state $q_0$, a finite tape alphabet containing $0$ and $1$, and a separate blank symbol. A transition reads the current state and scanned symbol, chooses a new state, writes a nonblank symbol and moves one cell left or right; no move to the left of the first cell is allowed. On a binary word $u$, the head starts at the first cell in state $q_0$, with $u$ followed by blanks. A run is a sequence of successive configurations, infinite or ending in a configuration with no legal successor.

For a designated state $q_r$ of $M$, the machine is *non-recurring through $q_r$ on $u$* if every run from this starting configuration has only finitely many configurations in state $q_r$. This permits an infinite run that eventually avoids $q_r$. On the empty word $\varepsilon$ the initial tape is blank.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §2, Definitions 4–7 and the definition of non-recurrence following Definition 7.
