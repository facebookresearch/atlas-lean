# Two reentrant-lock threads simulate a two-counter machine from prescribed holdings

Let $M$ have a finite control set $Q$, an initial state $q_s\in Q$, a final state $q_f\in Q$, and directed edges on $Q$ of the following kinds: internal, and increment, decrement, or zero test of counter $i\in\{1,2\}$. The counters are nonnegative integers. An increment adds one, a decrement subtracts one and requires a positive count, and a zero test leaves the count unchanged and requires it to be zero. Each edge leaves all other counters unchanged. The machine halts if a finite run from $(q_s,0,0)$ reaches control state $q_f$.

Use six distinct reentrant locks $l_i,r_i,t_i$ for $i\in\{1,2\}$. The first thread has the machine states as control vertices and translates internal, increment, and decrement edges into internal, $\operatorname{acq}(l_i)$, and $\operatorname{rel}(l_i)$ edges, respectively. A zero-test edge for counter $i$ from $p$ to $q$ is replaced by a path from $p$ to $q$ with labels

$$
\operatorname{acq}(t_i)\,\operatorname{rel}(r_i)\,\operatorname{acq}(l_i)\,\operatorname{rel}(t_i)\,\operatorname{acq}(r_i)\,\operatorname{rel}(l_i).
$$

These paths share their five intermediate vertices exactly when they have the same counter index $i$ and destination $q$; all intermediate vertices are outside $Q$. The second thread has a ready vertex $b$ and, for each $i\in\{1,2\}$, a path from $b$ back to $b$ with five intermediate vertices distinct from those of the other path, labeled

$$
\operatorname{acq}(l_i)\,\operatorname{rel}(t_i)\,\operatorname{acq}(r_i)\,\operatorname{rel}(l_i)\,\operatorname{acq}(t_i)\,\operatorname{rel}(r_i).
$$

There are no other edges. Start at $(q_s,b)$ with the first thread holding one instance of each $r_i$, the second holding one instance of each $t_i$, and all other counts zero. A finite execution reaches the control pair $(q_f,b)$, with no restriction on the final counts, if and only if $M$ halts.

## Depends on

- [Interleaving semantics for finite-state threads with reentrant locks](reentrant-lock-interleaving.md)

## Proof depends on

- [A three-lock handshake tests a reentrant lock count for zero](reentrant-lock-zero-test.md)

## Sources

- Rémi Bonnet, Rohit Chadha, P. Madhusudan, and Mahesh Viswanathan, "Reachability under Contextual Locking", Logical Methods in Computer Science 9(3), Article 21 (2013), doi:10.2168/LMCS-9(3:21)2013, arXiv:1308.2349v3, Section 4.2, proof of Lemma 4.1, pp. 14–15, first construction step; Appendix A, p. 17, simulation transitions.
