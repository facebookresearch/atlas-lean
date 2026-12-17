# Marker reduction from one-sided to relaxed Post correspondence

Let $((v_i,w_i))_{i=1}^r$ be an indexed list of pairs of nonempty finite words over a finite alphabet $A$, with $r\ge 1$ and designated first pair $(v_1,w_1)$. A one-sided solution is a sequence $i_1,\ldots,i_m$ with $m\ge 1$, $i_1=1$, and $1\le i_j\le r$ for every $j$, such that $v_{i_1}\cdots v_{i_m}=w_{i_1}\cdots w_{i_m}$ and $w_{i_1}\cdots w_{i_j}$ is a prefix of $v_{i_1}\cdots v_{i_j}$ for every $1\le j\le m$. Choose three distinct symbols $s,t,\beta$ outside $A$. Define $h_0$ and $h_1$ by replacing each letter $a\in A$ by $a\beta$ and $\beta a$, respectively, and concatenating the replacements in order. Form the relaxed Post correspondence instance with initial list entry $(s\beta h_0(v_1),s h_1(w_1))$, followed by $(h_0(v_i),h_1(w_i))$ for $1\le i\le r$, and final list entry $(t,\beta t)$. The original list has a one-sided solution if and only if the encoded list has a relaxed solution. In the forward direction, at each position $j$ of the encoded solution, one can choose the first component of the indexed pair as the longer-side word $x_j$ and the second component as the prefix-side word $y_j$, so that $y_1\cdots y_j$ is a prefix of $x_1\cdots x_j$.

## Depends on

- [Relaxed Post correspondence](relaxed-post-correspondence.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034; authors' manuscript, Section 3.1, one-sided variant preceding Lemma 2 and marker reduction in the proof of Lemma 2, pp. 9–10.
