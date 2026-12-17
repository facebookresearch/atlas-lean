# A reversible computation without a transition into its start state cannot repeat

Consider a deterministic binary Turing machine with a finite state set $Q$, an initial state $q_0\in Q$, and a set of halting states $H\subseteq Q$. A configuration is $(t,q,k)$, where $t:\mathbb Z\to\{0,1\}$ is zero outside a finite set, $q\in Q$, and $k\in\mathbb Z$ is the head position. At a nonhalting state $q$, the rule for $(q,t_k)$ chooses a new state, a replacement for $t_k$, and a head move of $-1$ or $1$; it leaves all other tape cells unchanged. Assume this update is injective on configurations with $q\notin H$ and that no update from such a configuration has internal state $q_0$ as its output. If a run starting at $(t,q_0,0)$ never enters $H$, its configurations at any two distinct nonnegative step numbers are different.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), e2614500123, doi:10.1073/pnas.2614500123; arXiv:2512.19156v5, Section 2.2, Definition 1 and Remark 1, pp. 4–5, and Section 3.3, proof of Corollary 2, p. 14.
