# Forward simulation inside the Fractran range

Let $F$ be a nonempty Fractran program, with canonical collection $\mathcal A_F$, bases $b_i=b^{i+1}$ and totalized step $f_F$ (a halt gives $0$). Write $S_i=\{0,\ldots,b_i-2\}$. If the residual $n_i$ of a canonical trajectory is in $S_i$, then for every $k\ge0$,

$$
n_{i+k}=f_F^{\,k}(n_i)\in S_{i+k}.
$$

Indeed, on $S_i$ the canonical step is $f_F$. A successful multiplication uses a fraction at most $b-1$, so $0\le f_F(n_i)\le (b-1)n_i<b_{i+1}-1$; the same bound holds at a halt. Iteration proves the assertion. The residual $b_i-1$ is **outside** $S_i$: its next value is $1\in S_{i+1}$, so its tail simulates the program on $1$, not necessarily on $b_i-1$.

## Depends on

- [The canonical collection of a Fractran program](fractran-type-canonical-collection.md)

## Proof depends on

- [Advancing a canonical trajectory by one digit-removal step](trajectory-succ.md)

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see §4, Definition 6 and the first paragraph of the proof of Theorem 2 (p. 9).
