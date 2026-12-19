# Approximating a prescribed time by integer-multiple returns

**Lemma (Teschl, §6.3, proof of Lemma 6.8, pp. 195–196).** Let $\Phi$ be the maximal flow of a $C^1$ vector field on an open subset $M$ of $\mathbb R^n$. Fix $\sigma\in\{-1,1\}$ and a compact set $C\subseteq M$ such that $\Phi(\sigma s,q)\in C$ whenever $q\in C$, $s\ge 0$, and the value is defined. Suppose $T_j>0$ tends to zero, $p_j\in C$ tends to $p\in C$, and $\Phi(\sigma T_j,p_j)=p_j$ for every $j$. For each prescribed $t\ge 0$, the nonnegative integers $n_j=\lfloor t/T_j\rfloor$ satisfy

$$
0\le t-n_jT_j<T_j,\qquad \Phi(\sigma n_jT_j,p_j)=p_j.
$$

Moreover, $(\sigma n_jT_j,p_j)$ converges to $(\sigma t,p)$ in the domain of $\Phi$.

**Proof.** One-sided completeness puts $(\sigma s,q)$ in the domain of $\Phi$ for every $q\in C$ and $s\ge 0$. For each $j$, the flow identity gives the return at time zero. If $k$ is a nonnegative integer and $\Phi(\sigma kT_j,p_j)=p_j$, composition gives

$$
\Phi(\sigma(k+1)T_j,p_j)=\Phi(\sigma T_j,\Phi(\sigma kT_j,p_j))=\Phi(\sigma T_j,p_j)=p_j.
$$

Thus the return holds at the chosen multiple $n_jT_j$. The floor inequality $n_j\le t/T_j<n_j+1$ gives $0\le t-n_jT_j<T_j$. Since $T_j\to 0$, the signed times $\sigma n_jT_j$ tend to $\sigma t$. Together with $p_j\to p$, this gives the stated convergence to the domain point $(\sigma t,p)$.

## Depends on

- [Maximal MFlow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Time maps of a compact invariant region](time-maps-of-a-compact-invariant-region.md)
- [Composition of flow maps](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=206), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §6.3, proof of Lemma 6.8, pp. 195–196 (choice of integer multiples and passage to the limit); Lemma 6.3, p. 193 (one-sided completeness); §6.2, (6.10)–(6.11), p. 189 (composition and time-zero identity), and p. 190 (time reversal).
