# Steady states of linear synthesis–degradation dynamics on a labeled digraph

**Setting.** On a finite vertex set take fixed nonnegative real rates: $W_{ij}$ for transitions from $i$ to $j$ (ignore loops), $s_i$ for synthesis and $d_i$ for degradation. At least one $d_i$ is positive, so the set cannot be empty. Edges are the positive rates. The Laplacian $L$ has $L_{ji}=W_{ij}$ for $i\ne j$ and zero column sums. Write

$$
F=L-\operatorname{diag}(d),\qquad x'=Fx+s.
$$

A steady state is a real vector $y$ with $Fy+s=0$. The complementary graph adds a vertex $\star$ with rates $s_i$ from $\star$ to $i$ and $d_i$ from $i$ to $\star$. For any vertex $k$ of this graph, let $\rho_k$ be the sum, over spanning trees directed towards $k$, of the products of their edge rates.

**Theorem.** The roadmap attributes these claims to Mirzaev and Bortz:

1. For every real initial vector at time zero there is exactly one solution on the real line.

2. If the complementary graph is strongly connected, $F$ is invertible and all its complex eigenvalues have strictly negative real part. There is a unique steady state $p$, with

    $$
    p=-F^{-1}s,\qquad p_i=\frac{\rho_i}{\rho_\star},\qquad
    \rho_\star>0,\qquad \sum_i d_i p_i=\sum_i s_i.
    $$

    Every solution converges to $p$ as $t\to+\infty$. For each $\varepsilon>0$ there is a $\delta>0$ such that every solution with $\|x(0)-p\|_\infty<\delta$ satisfies $\|x(t)-p\|_\infty<\varepsilon$ for all $t\ge0$.

3. Let $T$ be the union of the terminal strongly connected components $C$ of the original graph on which $d$ vanishes. Terminal means no edge leaves the component. Let $U$ be the remaining vertices, $N=F_{UU}$ and $B=F_{TU}$, with subscripts denoting restrictions. When the complementary graph is not strongly connected, $F_{UT}=0$, $N$ is invertible and a steady state exists if and only if

    $$
    s_T=0\qquad\text{and}\qquad BN^{-1}s_U=0.
    $$

    Both tests are vacuous for empty $T$.

4. Whenever a steady state exists, every solution converges to a steady state $y$ as $t\to+\infty$. The following block form specifies the roadmap's description by left and right null vectors. On $U$ put $y_U=-N^{-1}s_U$. On each component $C$ in $T$ let $r_i$ denote the spanning in-tree weight at $i$ computed within $C$ and put

    $$
    m_C=\sum_{i\in C}\big(x_i(0)-(F_{CU}N^{-1}(x_U(0)-y_U))_i\big).
    $$

    Then $\sum_{j\in C}r_j>0$ and $y_i=m_C r_i/\sum_{j\in C}r_j$ for $i\in C$.

## Informally uses

- [Non-positive inverse of a non-singular perturbed Laplacian](non-positive-inverse-of-a-perturbed-laplacian.md)

## Sources

- ATLAS roadmap at `915ba62653`, this page, Setting, Theorem (1)–(4) and Expansion, first paragraph. The explicit block form in (4) specifies the limit here; it is not transcribed from the paper.
- I. Mirzaev and D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014), Proposition 3.1 and Theorems 3.2–3.4 (not read; unverified).
