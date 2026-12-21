# Deterministic Turing machine with a right-infinite tape

A deterministic machine on a right-infinite tape is specified by a finite state set $Q$, a finite tape alphabet $\Sigma$ with a designated blank symbol $\#$, an initial state $q_0\in Q$, a set $F\subseteq Q$ of accepting states, and a transition function $\delta:Q\times\Sigma\to Q\times\Sigma\times\{-1,1\}$. Tape cells are indexed by the nonnegative integers. On input $w=w_1\cdots w_n\in\Sigma^*$, where $n\ge 0$ and $\Sigma^*$ denotes all finite words over $\Sigma$, the machine starts in $q_0$ with its head at cell $0$. Cell $j-1$ holds $w_j$ for $1\le j\le n$; every other cell holds $\#$. If the machine is in state $q$ at cell $c$ and reads $a$, then $\delta(q,a)=(p,b,h)$ instructs it to write $b$ at $c$, enter $p$, and move to $c+h$. A step is on-tape if $c+h\ge 0$. Require that in every configuration reachable from any input configuration by finitely many on-tape steps, including zero steps, the prescribed step is on-tape. Machines that would request a left move from cell $0$ on an input run are thus excluded. A word is accepted exactly when its run reaches a state in $F$, possibly at the initial configuration. The accepted language is the set of all such words.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jorge Pérez, Pablo Barceló, and Javier Marinkovic, “Attention is Turing Complete,” Journal of Machine Learning Research 22 (2021), Section 2, “Turing machine computations,” pp. 4–5, and Appendix B, proof of Lemma 10, p. 30. Published version: https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf
