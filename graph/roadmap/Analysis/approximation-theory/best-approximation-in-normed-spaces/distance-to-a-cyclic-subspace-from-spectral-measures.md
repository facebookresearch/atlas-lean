# Distance to a cyclic spectral subspace from scalar measures

Let $E$ be a projection-valued measure on the Borel sets of $\mathbb R$ acting on a separable complex Hilbert space, with inner product linear in its second argument. For $v\ne0$ and arbitrary $w$, set $\mu_x(B)=\|E(B)x\|^2$, $\eta(B)=\langle E(B)v,w\rangle$, and let $P$ project orthogonally onto the closed cyclic subspace $C_v=\overline{\operatorname{span}}\{E(B)v:B\text{ Borel}\}$. There is an $h\in L^2(\mu_v)$, unique up to $\mu_v$-null sets, with $d\eta=h\,d\mu_v$. It gives the residual spectral measure on **every** Borel set:

$$
 \mu_{w-Pw}(B)=\mu_w(B)-\int_B |h|^2\,d\mu_v.
$$

In particular the exact distance can also be read off without first finding the density:

$$
 \operatorname{dist}(w,C_v)^2=\|w\|^2-\int |h|^2\,d\mu_v
 =\|w\|^2-\sup_{\mathcal P}\sum_{B\in\mathcal P}\frac{|\eta(B)|^2}{\mu_v(B)},
$$

where $\mathcal P$ ranges over finite Borel partitions of $\mathbb R$ and zero-denominator terms are zero. Equality of the two positive scalar measures $\mu_w$ and $\mu_v$ alone does not imply $w\in C_v$.

## Depends on

- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/projection-valued-measures.md): disjoint Borel sets have orthogonal ranges and $E(B)E(D)=E(B\cap D)$. Self-adjointness makes $\langle E(B)v,w\rangle=\langle v,E(B)w\rangle$ the scalar coefficient with the stated convention.
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-complement.md): the residual is perpendicular to every finite linear combination of the spectral pieces of $v$, and hence to their closed span.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $L^2(\mu_v)$ uses the finite positive measure of the generating vector. A density for the complex coefficient means $\eta(B)=\int_B h\,d\mu_v$ on every Borel set.

## Proof depends on

- [Simple functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md): for a simple function $g=\sum_B c_B1_B$ on a finite partition, set $Jg=\sum_B c_B E(B)v$. Refinement does not change the vector, and orthogonality gives $\|Jg\|^2=\int |g|^2\,d\mu_v$. Simple-function density extends $J$ to an isometry onto $C_v$. Multiplication by $1_D$ corresponds to $E(D)$, first on simple functions and then by continuity.
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): write $Pw=Jh$. Then $\eta(B)=\langle J1_B,Jh\rangle=\int_B h\,d\mu_v$. This determines $h$ uniquely since indicators span a dense subspace. The subspace $C_v$ is invariant under $E(B)$ by the indicator rule; its orthogonal complement is also invariant because the projection is self-adjoint. Thus $E(B)Pw$ and $E(B)(w-Pw)$ are orthogonal, and the squared norm of the first is $\|J(1_Bh)\|^2=\int_B|h|^2\,d\mu_v$. Subtract from $\mu_w(B)$ to obtain the local identity.
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): on a finite partition with $\mu_v(B)>0$, normalize $E(B)v$ to a unit vector. The best approximation to $w$ in the span of these orthogonal vectors is $\sum_B [\eta(B)/\mu_v(B)] E(B)v$, omitting zero pieces. Its squared norm is the partition sum in the statement. Refinement enlarges the subspace, and the union of these subspaces is dense in $C_v$: finitely many Borel sets admit a common finite partition. The supremum of the captured squared norm therefore equals $\|Pw\|^2$. For the last assertion take the spectral measure of the identity on $\mathbb C^2$, and take $v,w$ to be the two coordinate unit vectors. Both positive measures are unit atoms at one, but $\eta=0$ and the distance is one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=117), AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.22)–(3.23), printed p. 103; (3.35)–(3.38) and Lemma 3.3, pp. 105–106. Teschl gives the coefficient densities under spectral multiplication, the reducing cyclic subspace, and its scalar multiplication model. The distance formula, its finite-partition version and the residual-measure identity for a second vector are deductions.
