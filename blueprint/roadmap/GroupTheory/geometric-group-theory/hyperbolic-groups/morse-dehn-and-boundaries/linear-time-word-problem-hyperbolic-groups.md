# Linear-time word problem for word-hyperbolic groups

Every word-hyperbolic group $G$ has a word problem decidable in deterministic linear time $O(|w| + 1)$: using a fixed finite Dehn presentation, a two-stack implementation of Dehn's algorithm with free cancellation tests whether a word $w$ represents the identity in linear time.

**Theorem (Domanski–Anshel; Gromov; Epstein et al.).** Let $G$ be a word-hyperbolic group and let $\langle S \mid u_1 v_1^{-1}, \dots, u_k v_k^{-1} \rangle$ be a finite Dehn presentation of $G$ (with $k \ge 0$ and $|v_j| < |u_j|$ for all $1 \le j \le k$). Set $M = \max(\{2\} \cup \{|u_j| : 1 \le j \le k\})$. Then there is a deterministic algorithm that, given any word $w \in (S \cup S^{-1})^*$, decides whether $w = 1$ in $G$ in time $O(|w| + 1)$ (with constant depending only on the fixed Dehn presentation).

**Proof.** Maintain two stacks $L$ (processed prefix, invariant: $L$ is freely reduced and contains no $u_j$ as a subword) and $R$ (unprocessed suffix, initialized with $w$). At each step, pop the top letter $s$ from $R$:

1. If $L$ is nonempty and its top letter is $s^{-1}$, pop $s^{-1}$ from $L$ (free cancellation, reducing $|L| + |R|$ by $2$).
2. Otherwise push $s$ onto $L$ and check whether any $u_j$ ($1 \le j \le k$) appears as a suffix of $L$ (inspecting at most the last $M$ letters of $L$, in $O((k + 1)M)$ time). If some $u_j$ matches, pop $|u_j|$ letters from $L$ and push the letters of $v_j$ (in reverse order so its first letter sits on top) onto $R$, reducing $|L| + |R|$ by $|u_j| - |v_j| \ge 1$.

Repeat until $R$ is empty; accept if and only if $L$ is empty. Every free cancellation or Dehn replacement strictly decreases the potential $|L| + |R|$ by at least $1$, so at most $|w|$ reductions occur in total. Each Dehn replacement pushes at most $M - 1$ letters back onto $R$, so the total number of loop iterations is at most $|w| + (M - 1)|w| = M |w|$, giving total runtime $O(|w| + 1)$. Because $L$ terminates freely reduced with no $u_j$ subword and represents the same element of $G$ as $w$, the Dehn-presentation property ensures $L$ is empty if and only if $w = 1$ in $G$. (By Holt, the word problem of a word-hyperbolic group is in fact decidable in real time on a multi-tape Turing machine.)

## Depends on

- [Dehn presentation](../dehn-presentation.md)
- [Dehn's algorithm solves the word problem of a Dehn presentation](../dehns-algorithm.md)
- [Word-hyperbolic groups](../is-hyperbolic.md)
- [Hyperbolic groups have solvable word problem](../word-problem-solvable-of-is-hyperbolic.md)

## Proof depends on

- [Every word-hyperbolic group has a Dehn presentation on any non-empty finite generating set](../hyperbolic-groups-have-dehn-presentations.md)
- [Dehn's algorithm solves the word problem of a Dehn presentation](../dehns-algorithm.md)

## Sources

- B. Domanski and M. Anshel, *The complexity of Dehn's algorithm for word problems in groups*, Journal of Algorithms 6 (1985), 543–549, [DOI 10.1016/0196-6774(85)90031-8](https://doi.org/10.1016/0196-6774%2885%2990031-8).
- David B. A. Epstein, James W. Cannon, Derek F. Holt, Silvio V. F. Levy, Michael S. Paterson, and William P. Thurston, *Word Processing in Groups*, Jones and Bartlett Publishers, 1992, Chapter 2.
- Derek F. Holt, *Word-hyperbolic groups have real-time word problem*, International Journal of Algebra and Computation 10 (2000), 221–227, [DOI 10.1142/S0218196700000078](https://doi.org/10.1142/S0218196700000078).
