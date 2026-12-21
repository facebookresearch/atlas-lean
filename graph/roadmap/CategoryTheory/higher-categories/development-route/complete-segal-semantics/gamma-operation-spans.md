# All-arity operations of a special Γ diagram

Write $\langle m\rangle=\{0,\ldots,m\}$ with basepoint $0$. Use pointed functions and the convention $\Gamma=\mathrm{Fin}_*^{\mathrm{op}}$, so the diagram is **covariant** in finite pointed sets. Fix a finite height $n$ and a strict functor $A:\mathrm{Fin}_*\to\mathrm{CSS}_n$ to complete $n$-fold Segal spaces. At height zero use spaces. Write $A_m=A(\langle m\rangle)$ and $X=A_1$.

For $1\le i\le m$, let $\rho_i:\langle m\rangle\to\langle1\rangle$ send just $i$ to $1$. Specialness means that for every $m\ge0$ and every categorical index $\mathbf k\in\mathbb N^n$ the comparison

$$
s_{m,\mathbf k}=(A(\rho_i)_{\mathbf k})_{i=1}^m:
(A_m)_{\mathbf k}\longrightarrow (X_{\mathbf k})^m
$$

is a weak equivalence of spaces. This includes indices with zero entries and the empty index at height zero. For $m=0$ the target is a point, not a chosen vertex of $A_0$.

For a special diagram, the operation indexed by $u:\langle m\rangle\to\langle r\rangle$ is represented, in every such degree, by

$$
X^m \xleftarrow[\sim]{s_m} A_m \xrightarrow{A(u)} A_r \xrightarrow[\sim]{s_r} X^r .
$$

Here the indices have been suppressed. For $1\le j\le r$ the pointed function giving output $j$ is $\rho_j\circ u$: its inputs are precisely the labels in $u^{-1}(j)$. Labels sent to the basepoint are discarded. The fold sends all positive labels to $1$; the empty fold gives the unit $*\xleftarrow{\sim}A_0\to X$. For an empty fibre the map $\rho_j\circ u$ factors through $\langle0\rangle$, so this output uses the unit. A permutation acts on the labels, fixing $0$.

Substitution uses $A(v\circ u)=A(v)\circ A(u)$ for every subsequent pointed map $v$. For example, the two ways of first folding a consecutive pair among three inputs and then folding the two outputs use the same three-input fold. This is the associativity comparison at the level of the indexing diagram, not strict associativity of a chosen binary product. The coherence data are the whole functor on strings of pointed maps, including identities, together with the simplicial structure in every categorical direction. The maps $A(u)$ commute with all faces and degeneracies. The comparison $s_m$ is inverted only in the derived interpretation; no strict inverse on tuples is part of the definition.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/abs/1502.06526v3), *Advances in Mathematics* 307 (2017), 147–223. Author manuscript, Definitions 2.6, 2.7, 2.9 and 6.1, Remark 6.2, Definition 6.3 and Definition 6.10 (pp. 11–12, 31 and 33), for the indices, variance, specialness and unit.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), *Algebraic & Geometric Topology* 19 (2019), 533–655, Definitions 3.1 and 3.3, Remarks 3.2 and 3.4 and Examples 3.8 and 3.10 (pp. 566–569). Their Γ denotes the category of pointed sets itself. Example 3.8 interprets the span on the homotopy category in the one-fold case.
