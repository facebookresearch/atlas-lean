# Every integer trajectory enters the Fractran range

Let $F$ be a nonempty Fractran program and start the trajectory of $\mathcal A_F$ at any $n_0\in\mathbb Z$. There is an index $i\ge0$ for which $0\le n_i<b_i-1$. Thus the entry is into the range where the step agrees with Fractran, not just into a complete set of residues.

Write $n_i=q b_i+r$, $0\le r<b_i$. The next residual is $q+h_i(r)$, where $0\le h_i(r)\le (b-1)r$ even at the exceptional residue: there $r=b_i-1\ge1$ and $h_i(r)=1$.

- If $n_i<-1$, then $q=\lfloor n_i/b_i\rfloor>n_i$, so the residual increases strictly while it stays below $-1$. At $n_i=-1$ the quotient is $-1$ and the exceptional residue contributes $1$, giving $n_{i+1}=0$.
- Once $n_i\ge0$, residuals stay nonnegative. If $q\ge b-1$, then $n_i-n_{i+1}\ge (b_i-1)q-(b-2)r\ge b_i-1>0$. Such decreases cannot continue indefinitely.
- When $0\le q<b-1$, the next residual is at most $(b-2)+(b-1)(b_i-1)=(b-1)b_i-1<b_{i+1}-1$. In particular, the exceptional **value** $b_i-1$ enters at $1$; for other integers of the same residue the next value is $q+1$.

## Depends on

- [The canonical collection of a Fractran program](fractran-type-canonical-collection.md)

## Proof depends on

- [Advancing a canonical trajectory by one digit-removal step](trajectory-succ.md)

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see §4, equation (3), Definition 6 and the positive- and negative-start arguments in the proof of Theorem 2 (pp. 9–10).
