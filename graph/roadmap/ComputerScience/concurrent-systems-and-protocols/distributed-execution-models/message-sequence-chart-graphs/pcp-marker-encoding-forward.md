# The marker encoding preserves one-sided Post correspondence solutions

Let $(v_i,w_i)_{i=1}^r$ be a one-sided Post correspondence instance over a finite alphabet $\Sigma$, with pair $1$ designated as initial. Adjoin three mutually distinct symbols $H,T,\beta$ outside $\Sigma$. For each letter $a\in\Sigma$, put $h_v(a)=a\beta$ and $h_w(a)=\beta a$. Extend both maps to words by concatenating letter images in order, with the empty word mapped to the empty word. Form the relaxed Post correspondence instance with opening pair $(H\beta h_v(v_1),Hh_w(w_1))$, ordinary pairs $(h_v(v_i),h_w(w_i))$ for $1\le i\le r$, and closing pair $(T,\beta T)$. If the one-sided instance has a solution, then this relaxed instance has a solution.

## Depends on

- [One-sided Post correspondence](one-sided-post-correspondence.md)
- [Relaxed Post correspondence](relaxed-post-correspondence.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034, Section 3.1, proof of Lemma 2, forward direction of the encoding claim, authors' manuscript p. 10.
