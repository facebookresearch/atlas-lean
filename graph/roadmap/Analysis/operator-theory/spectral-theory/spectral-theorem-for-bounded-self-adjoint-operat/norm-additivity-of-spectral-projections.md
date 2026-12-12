# When spectral projections are countably additive in operator norm

Let $A$ be a bounded self-adjoint operator on a nonzero separable complex Hilbert space, and let $P$ be its spectral measure on $\mathbb R$. It is countably additive in **operator norm** if and only if $\sigma(A)$ is finite. The multiplicities of its spectral values need not be finite. In fact the operator-norm variation counts the distinct spectral values:

$$
\sup_{\mathcal P}\sum_{B\in\mathcal P}\|P(B)\|=\#\sigma(A),
$$

where the supremum ranges over finite Borel partitions of the real line and the right side is $+\infty$ for infinite spectrum. In the infinite case there are disjoint Borel intervals for which the difference between the projection of their union and **every** finite partial sum has norm one. Moreover any projection-valued probability measure $Q$ on the same space supported on a finite set satisfies $\sup_{B\text{ Borel}}\|P(B)-Q(B)\|=1$.

## Depends on

- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): for disjoint sets the sum of the projections always converges after applying it to each fixed vector. Norm countable additivity instead requires convergence uniformly over the unit ball. Finite support of $Q$ means $Q(F)=I$ for some finite subset $F$ of the real line.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md): the norm of a nonzero orthogonal projection is one: it fixes a unit vector in its range and never increases lengths.

## Proof depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md): in spectral coordinates $P(B)$ multiplies by the indicator that the real coordinate takes values in $B$. The support of $P$ is the spectrum: if the interval $(x-\varepsilon,x+\varepsilon)$ has projection zero, division by the coordinate minus $x$ away from that interval gives a bounded inverse to $A-xI$. If all such projections are nonzero, take a unit vector in the range for each $\varepsilon$; its image under $A-xI$ has norm at most $\varepsilon$, precluding a bounded inverse. The complement of the spectrum is covered by countably many intervals of projection zero, hence also has projection zero. For a spectrum of size $m$, each spectral singleton has nonzero projection (isolate it in an interval), and each Borel projection is the sum of the singleton projections it contains. In a disjoint sequence at most $m$ terms can be nonzero. In a partition at most $m$ parts contribute to the variation; isolating all $m$ points attains that value.
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): if the bounded real spectrum is infinite it contains an infinite strictly monotone sequence (take distinct points approaching an accumulation point from one side). Choose disjoint open intervals about these points, of radii less than half the distances to their neighbors. Each interval has a nonzero projection. In the countable sum, subtracting any finite partial sum leaves the nonzero orthogonal projection of the remaining intervals, of norm one. In finite partitions use the first $m$ intervals and their complement to get variation at least $m$ for every $m$. Finally, if $Q$ is supported on a finite set $F$, a spectral point outside $F$ has an interval disjoint from $F$ with nonzero $P$ projection and zero $Q$ projection. This gives distance at least one. For any orthogonal projections $S,T$, $(S-T)x=(I-T)Sx-T(I-S)x$ is a sum of orthogonal terms; its squared norm is at most $\|Sx\|^2+\|(I-S)x\|^2=\|x\|^2$. Thus distance one is exact even if $P$ and $Q$ do not commute.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=112), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.5) and the discussion of strong versus operator-norm countable additivity on printed p. 100; Theorem 3.7 and Corollary 3.8, (3.55)–(3.56), p. 110. Teschl gives the multiplication example and the support criterion. The finite-spectrum characterization, exact variation and uniform distance from finite-support spectral measures are deductions here.
