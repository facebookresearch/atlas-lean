# A uniformly Cauchy diagonal subsequence of curves

Let $I$ be a compact real interval and $(t_r)_{r\ge 1}$ a sequence in $I$ whose range is dense in $I$. Repetitions are allowed, so $I$ may be a singleton. Let $n$ be a natural number and let $g_j:I\to\mathbb R^n$, $j\ge 1$, be continuous. Use the Euclidean norm. Suppose there is a real $M$ with $\|g_j(t)\|\le M$ for all $j$ and $t\in I$. For every $\varepsilon>0$ suppose there is a $\delta>0$ such that for all $s,t\in I$ with $|s-t|<\delta$ and all $j$,

$$
\|g_j(s)-g_j(t)\|\le\varepsilon.
$$

There are strictly increasing maps $\sigma_r$ from the positive integers to themselves, one for each $r\ge 1$, with the following properties:

- Each $\sigma_{r+1}$ is a subsequence of $\sigma_r$.
- For $1\le i\le r$, the sequence $g_{\sigma_r(k)}(t_i)$ converges in $\mathbb R^n$ as $k\to\infty$.
- The diagonal indices $j_k=\sigma_k(k)$ increase strictly. The curves $g_{j_k}$ converge pointwise at every $t_i$ and are uniformly Cauchy on $I$: for every $\varepsilon>0$ there is a positive integer $N$ for which

    $$
    \|g_{j_k}(t)-g_{j_\ell}(t)\|\le\varepsilon
    \qquad(k,\ell\ge N,\ t\in I).
    $$

## Depends on

- [Euclidean space](../../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [The uniform Cauchy criterion in a pseudometric space](../../../../banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/uniform-cauchy-criterion.md)

## Proof depends on

- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md)
- [Sequences in a compact set have convergent subsequences](../../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Sources

- A. Freire, [*Ascoli-Arzela Theorem-notes*](https://web.math.utk.edu/~afreire/teaching/m447f16/AscoliArzelaNotes.pdf#page=3), University of Tennessee, Knoxville, Math 447, version of 10 October 2017, p. 2 for the finite-dimensional target, Proposition 2 and its proof on p. 4 for the nested subsequences and their diagonal, and Proposition 1 and its proof on pp. 3–4 for the uniform Cauchy estimate on a compact set.
- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=66), author's preliminary version, §2.7, (2.70) and the proof of Theorem 2.18, p. 55, for the curve notation. [Published edition](https://doi.org/10.1090/gsm/140), AMS, Graduate Studies in Mathematics 140 (2012) (not read; unverified).
