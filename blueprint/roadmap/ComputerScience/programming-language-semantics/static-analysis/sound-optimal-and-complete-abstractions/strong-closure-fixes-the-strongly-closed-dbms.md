# Strong closure fixes the strongly closed DBMs

This page characterizes the coherent difference-bound matrices (DBMs) that the strong closure algorithm for octagons leaves unchanged, over a numerical set other than the integers.

With the notation of [difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md), work over a numerical set $\mathbb{I} \ne \mathbb{Z}$ (such as $\mathbb{Q}$ or $\mathbb{R}$), extended by $+\infty$, with variables $v_0, \dots, v_{N-1}$. Each $v_k$ has a positive form $v_k^+$, read as $+v_k$, with index $2k$, and a negative form $v_k^-$, read as $-v_k$, with index $2k+1$. For an index $i$, $\bar\imath = i \oplus 1$ (bitwise exclusive or) is the index of the other form of the same variable. A DBM $m^+$ over the $2N$ forms is a $2N \times 2N$ matrix with entries in $\mathbb{I} \cup \{+\infty\}$, where $m^+_{ij}$ bounds $v_j - v_i$. It is *coherent* if $m^+_{ij} = m^+_{\bar\jmath\bar\imath}$ for all $i, j$. Its domain over the forms is $D(m^+) = \{s \in \mathbb{I}^{2N} : s_j - s_i \le m^+_{ij} \text{ for all } i, j\}$, and its octagon is $D^+(m^+) = \{(s_0, \dots, s_{N-1}) \in \mathbb{I}^N : (s_0, -s_0, \dots, s_{N-1}, -s_{N-1}) \in D(m^+)\}$.

A coherent DBM $m^+$ is *strongly closed* if it is coherent, it is closed ($m^+_{ii} = 0$ and $m^+_{ij} \le m^+_{ik} + m^+_{kj}$ for all $i, j, k$), and $m^+_{ij} \le (m^+_{i\bar\imath} + m^+_{\bar\jmath j})/2$ for all $i, j$. The *strong closure* $(m^+)^\bullet = m^+_N$ is computed by $N$ rounds $m^+_0 = m^+$, $m^+_{k+1} = S^+(C^+_{2k}(m^+_k))$ for $0 \le k < N$, in time $O(N^3)$, where, for a $2N \times 2N$ matrix $n$, the closure step through both forms of $v_k$ is $[C^+_{2k}(n)]_{ii} = 0$ and, for $i \ne j$,

$$[C^+_{2k}(n)]_{ij} = \min\bigl(n_{ij},\ n_{i,2k} + n_{2k,j},\ n_{i,2k+1} + n_{2k+1,j},\ n_{i,2k} + n_{2k,2k+1} + n_{2k+1,j},\ n_{i,2k+1} + n_{2k+1,2k} + n_{2k,j}\bigr)$$

and the tightening is $[S^+(n)]_{ij} = \min(n_{ij}, (n_{i\bar\imath} + n_{\bar\jmath j})/2)$.

**Theorem.** For a coherent $m^+$ whose octagon is nonempty, $m^+ = (m^+)^\bullet$ if and only if $m^+$ is strongly closed.

## Depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)

## Proof depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)

## Sources

- A. Miné, "The octagon abstract domain", *Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001)*, IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836, author copy <https://arxiv.org/abs/cs/0703084>: Section V.C, Theorem 4.1.
