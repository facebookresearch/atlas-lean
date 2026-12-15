# The canonical collection of a Fractran program

Let $F=(F_1,\ldots,F_m)$ be a nonempty [Fractran program](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/fractran-programs.md). For $n>0$, let $f_F(n)=nF_j$ for the first fraction giving an integer, and let $f_F(n)=0$ if none does. At $0$ the program halts immediately; set $f_F(0)=0$. Thus a positive input halts exactly when its iterates under $f_F$ reach $0$.

Set $b=1+\lceil\max_j F_j\rceil$ and $b_i=b^{i+1}$ for $i\ge0$. At place $i$, prescribe a value for each residue $0\le r<b_i$:

$$
h_i(r)=\begin{cases}
f_F(r) & 0\le r<b_i-1,\\
1 & r=b_i-1.
\end{cases}
$$

The **Fractran-type canonical collection** $\mathcal A_F$ uses the digit sets $T_i=\{r-b_i h_i(r):0\le r<b_i\}$ and places $A_i=(\prod_{j<i}b_j)T_i$. Each digit represents its defining residue, and the digit at residue $0$ is $0$. For any integer written $n=q b_i+r$ with $0\le r<b_i$, its digit-removal step is therefore $f_i(n)=q+h_i(r)$. In particular $f_i(b_i-1)=1$, whereas an arbitrary integer with that residue goes to $q+1$.

## Depends on

- [Fractran programs](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/generalized-collatz-problem/fractran-programs.md)
- [Canonical collections for the integers](canonical-collections-for-the-integers.md)

## Proof depends on

None.

## Sources

- Andrei Zabolotskii, “Additive systems for $\mathbb Z$ are undecidable,” *Journal of Combinatorial Mathematics and Combinatorial Computing* 130 (2026), 241–253, [doi:10.61091/jcmcc130-16](https://doi.org/10.61091/jcmcc130-16). In [arXiv:2508.17285v2](https://arxiv.org/abs/2508.17285v2), see Definition 4, §4, equations (2)–(3), and Definition 6 with the zero-input convention preceding it.
