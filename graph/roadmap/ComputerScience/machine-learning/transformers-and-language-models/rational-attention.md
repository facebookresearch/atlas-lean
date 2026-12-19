# Rational attention and averaging over maxima

Let $d,n\ge 1$. A query $q$, keys $k_1,\ldots,k_n$ and values $v_1,\ldots,v_n$ are vectors in $\mathbb Q^d$.
A score function $S:\mathbb Q^d\times\mathbb Q^d\to\mathbb Q$ gives $s_j=S(q,k_j)$.
In the normalization used by Pérez, Barceló and Marinković, each score receives a nonnegative rational weight $b_j$ and the total weight is positive. The attention output is

$$
\operatorname{Att}(q,K,V)=\frac{\sum_{j=1}^n b_jv_j}{\sum_{j=1}^n b_j},
\qquad K=(k_j)_{j=1}^n,\quad V=(v_j)_{j=1}^n.
$$

For a given score row $(s_1,\ldots,s_n)$ the normalization assigns $b_j=g(s_j)$ for one function $g:\mathbb Q\to\mathbb Q_{\ge 0}$ shared by all positions in the row; the source allows $g$ to depend on the row. The normalization is **pointwise** if one $g$ serves every score row, whatever its length. For **hard attention** in this convention, $b_j$ is $1$ if $s_j=\max_{1\le i\le n}s_i$ and $0$ otherwise; its $g$ depends on the row through the maximum, so it is not pointwise. Thus each of the $m$ maximizing positions gets normalized weight $1/m$, counting repeated entries separately. There is no choice of a single winner in a tie.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §3, equations (2) and (3) and the hardmax convention, pp. 5–6; Appendix A, p. 22, where one weight function is applied to rows of different lengths.
