# Reachability set of a branching VASS with set-valued inputs

Fix an integer $d\ge 1$ and write $\mathbb N=\{0,1,2,\ldots\}$. In the set-input convention, a branching VASS consists of a finite nonempty state set $Q$ and a finite set $\Delta$ of triples $(S,a,q)$ with $S\subseteq Q$, $a\in\mathbb Z^d$, and $q\in Q$. The set $S$ specifies the input states, with no repetition; $a$ is the displacement and $q$ the output state. A rule is initial, unary, or branching according as $|S|$ is zero, one, or at least two. The reachability set is the least subset $C\subseteq Q\times\mathbb N^d$, under inclusion, with the following closure property: for each $(S,a,q)\in\Delta$ and each choice of a vector $x_r$ with $(r,x_r)\in C$ for every $r\in S$, the pair $(q,y)$ belongs to $C$ whenever the componentwise sum $y=a+\sum_{r\in S}x_r$ lies in $\mathbb N^d$. The empty sum is the zero vector, so an initial rule contributes $(q,a)$ exactly when $a$ is nonnegative in every coordinate.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. Bizière, T. Hilaire, J. Leroux, and G. Sutre, "On the Reachability Problem for Two-Dimensional Branching VASS", 50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025), LIPIcs 345 (2025), doi:10.4230/LIPIcs.MFCS.2025.22, Section 3, p. 22:4, including footnote 1.
