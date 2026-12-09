# Strong closure gives the least octagon DBM

This page compares the strong closure of an octagon DBM with all coherent DBMs that describe the same octagon, over a numerical set other than the integers, and so asks whether the strong closure is a normal form.

With the notation of [difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md), work over a numerical set $\mathbb{I} \ne \mathbb{Z}$ (such as $\mathbb{Q}$ or $\mathbb{R}$), extended by $+\infty$, with variables $v_0, \dots, v_{N-1}$. Each $v_k$ has a positive form $v_k^+$, read as $+v_k$, with index $2k$, and a negative form $v_k^-$, read as $-v_k$, with index $2k+1$. For an index $i$, $\bar\imath = i \oplus 1$ (bitwise exclusive or) is the index of the other form of the same variable. A DBM $m^+$ over the $2N$ forms is a $2N \times 2N$ matrix with entries in $\mathbb{I} \cup \{+\infty\}$, where $m^+_{ij}$ bounds $v_j - v_i$. It is *coherent* if $m^+_{ij} = m^+_{\bar\jmath\bar\imath}$ for all $i, j$. Its domain over the forms is $D(m^+) = \{s \in \mathbb{I}^{2N} : s_j - s_i \le m^+_{ij} \text{ for all } i, j\}$, and its octagon is $D^+(m^+) = \{(s_0, \dots, s_{N-1}) \in \mathbb{I}^N : (s_0, -s_0, \dots, s_{N-1}, -s_{N-1}) \in D(m^+)\}$. DBMs are ordered pointwise: $m^+ \trianglelefteq n^+$ if $m^+_{ij} \le n^+_{ij}$ for all $i, j$.

The *strong closure* $(m^+)^\bullet = m^+_N$ is computed by $N$ rounds $m^+_0 = m^+$, $m^+_{k+1} = S^+(C^+_{2k}(m^+_k))$ for $0 \le k < N$, in time $O(N^3)$, where, for a $2N \times 2N$ matrix $n$, the closure step through both forms of $v_k$ is $[C^+_{2k}(n)]_{ii} = 0$ and, for $i \ne j$,

$$[C^+_{2k}(n)]_{ij} = \min\bigl(n_{ij},\ n_{i,2k} + n_{2k,j},\ n_{i,2k+1} + n_{2k+1,j},\ n_{i,2k} + n_{2k,2k+1} + n_{2k+1,j},\ n_{i,2k+1} + n_{2k+1,2k} + n_{2k,j}\bigr)$$

and the tightening is $[S^+(n)]_{ij} = \min(n_{ij}, (n_{i\bar\imath} + n_{\bar\jmath j})/2)$. The diagonal clause matters: for one variable and the matrix with every entry $+\infty$, the minimum alone changes nothing, although zeros on the diagonal give a smaller matrix with the same octagon. Ordinary shortest-path closure does not suffice: from $v_0^+ - v_0^- \le 2$ and $v_1^+ - v_1^- \le 4$, that is $x \le 1$ and $y \le 2$, only the tightening derives $v_0^+ - v_1^- \le 3$, that is $x + y \le 3$.

**Theorem (Normal form).** For a coherent $m^+$ whose octagon is nonempty, $(m^+)^\bullet$ is the least coherent DBM, for the pointwise order, among those with the same octagon as $m^+$.

Over $\mathbb{Z}$ the strong closure is not the least representation: from $2x \le 2c + 1$ for an integer $x$ it does not derive $2x \le 2c$, so the integer case needs an additional tightening of such bounds.

## Depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)

## Proof depends on

- [Difference-bound matrices and octagons](difference-bound-matrices-and-octagons.md)
- [Saturation of the octagon strong closure](saturation-of-the-octagon-strong-closure.md)

## Sources

- A. Miné, "The octagon abstract domain", *Proceedings of the Eighth Working Conference on Reverse Engineering (WCRE 2001)*, IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836, author copy <https://arxiv.org/abs/cs/0703084>: Section V.C, Theorem 4.3.
