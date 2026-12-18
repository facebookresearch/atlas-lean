# Guarded affine loop for a Post correspondence instance

Let $P$ be an instance of the Post correspondence problem (PCP) with $N \ge 1$ distinct
pairs of words $(u_i,v_i)$, indexed by $1 \le i \le N$, over a finite alphabet. Use a binary
encoding of words that respects concatenation and sends the empty word $\varepsilon$ to
the empty bit string. Write $b(w)$ for the number of bits of the code of a word $w$ and
$c(w)$ for its value in base two, most significant bit first, with $c(\varepsilon)=0$.
Require that $c$ distinguish all words, including $\varepsilon$.

The guarded probabilistic loop has variables $x,y,t$ and locations $q_0,q_1$. It starts
at $q_0$ with all variables zero. Its first transition goes unconditionally to $q_1$ with
probability $1$ and sets all three variables to zero. All subsequent transitions return
to $q_1$:

- If $x=y$ and $x>0$, set $t$ to $1$ with probability $1$, leaving $x,y$ unchanged.
- If $x\ne y$ or $x\le 0$, choose an index $i$ with probability $1/N$ each, leave $t$
  unchanged and update $x,y$ simultaneously by

    $$
    (x,y) \gets \bigl(2^{b(u_i)}x+c(u_i),\;2^{b(v_i)}y+c(v_i)\bigr).
    $$

## Depends on

- [The Post correspondence problem](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)
- [Moment invariant ideal of a probabilistic loop](../moment-invariant-ideal.md)

## Proof depends on

None.

## Sources

- Julian Müllner, Marcel Moosbrugger and Laura Kovács, [*Strong Invariants Are Hard: On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs*](https://arxiv.org/abs/2307.10902v2), arXiv:2307.10902v2 (2023), §2.1, pp. 4–5, and §5.3, Figure 3 and the binary encoding in the proof of Theorem 5.8, pp. 21–22. Published in [*Proceedings of the ACM on Programming Languages* 8 (POPL), 882–910 (2024)](https://doi.org/10.1145/3632872).
