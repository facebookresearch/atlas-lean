# Recovering initial velocity from one displacement snapshot of an interval wave

Consider $u_{tt}=c^2u_{xx}$ on $(0,L)$, with $c,L>0$, zero displacement at the two endpoints, zero initial displacement, and initial velocity $h\in L^2(0,L)$. At time $T>0$ observe the entire displacement $S_Th=u(\cdot,T)$. Write $h_n,y_n$ for the coefficients of $h$ and an observed displacement $y$ in the orthonormal basis $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $n\ge1$. Put $\omega_n=c\pi n/L$, $\alpha=cT/L$. Measure the data in the space $Y$ of displacements with

$$
 \|y\|_Y^2=\sum_{n\ge1}\omega_n^2|y_n|^2<\infty.
$$

The snapshot has $y_n=h_n\sin(\pi n\alpha)/\omega_n$. Two different regimes follow.

- If $\alpha=p/q$ in lowest terms, the invisible velocities are exactly those supported on the indices divisible by $q$. The range is the closed subspace of $Y$ with $y_{kq}=0$ for all $k\ge1$. For $q\ge2$ inversion on the orthogonal complement of the invisible modes is bounded, with exact norm $1/\sin(\pi/q)$ from $Y$ to $L^2$. If $q=1$, every snapshot is zero.
- If $\alpha$ is irrational, the snapshot determines the velocity uniquely. Its range is dense but not closed in $Y$, and recovery is not bounded even in the $Y$ norm: there are unit velocities with snapshots tending to zero in $Y$.

In either case the visible velocity coefficients are recovered by $h_n=\omega_n y_n/\sin(\pi n\alpha)$ whenever the denominator is nonzero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the unknown velocity and its norm are taken with respect to Lebesgue measure on $(0,L)$. A snapshot is an entire spatial profile at one time, not a single point observation.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the sine Hilbert basis to $(0,L)$. For initial velocity $e_n$ the scalar amplitude solves $a_n^{\prime\prime}+\omega_n^2a_n=0$, $a_n(0)=0$, $a_n^\prime(0)=1$, giving $a_n(T)=\sin(\omega_nT)/\omega_n$. This proves the multiplier formula for finite sums. Its bound $\|S_Th\|_Y\le\|h\|_2$ extends it by density to all $L^2$ velocities, with the solution understood in the energy sense. For $\alpha=p/q$, coprimality makes $np$ run through all residues modulo $q$. The positive values of $|\sin(\pi np/q)|$ thus have minimum $\sin(\pi/q)$ when $q\ge2$. Division recovers every datum with the invisible coefficients zero, and a single mode realizing that minimum gives the exact inverse norm.
- [Derivative function of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-deriv.md): for finite sine sums orthogonality of the differentiated cosine modes gives $\|y\|_Y=c\|y^\prime\|_2$, so the chosen data norm already compensates for one spatial derivative. For irrational $\alpha$ no sine multiplier vanishes, and finite sine sums belong to the range and are dense in $Y$. Divide $[0,1)$ into $N$ equal intervals and put the $N+1$ fractional parts of $0,\alpha,\ldots,N\alpha$ into them. Two lie in one interval, giving $1\le n\le N$ with $|\sin(\pi n\alpha)|\le\pi/N$. Each fixed positive $n$ has a nonzero multiplier, so one can successively select distinct $n_j$ with $0<|\sin(\pi n_j\alpha)|\le2^{-j}$. The unit velocities $e_{n_j}$ then have vanishing snapshot norms. Finally set $y_{n_j}=\sin(\pi n_j\alpha)/\omega_{n_j}$ and all other coefficients to zero. This defines $y\in Y$ as $\sum_j4^{-j}<\infty$, but its only possible preimage has $h_{n_j}=1$ for every $j$ and is not in $L^2$. Thus the dense range is proper and cannot be closed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=141), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.1, (4.1.1)–(4.1.3), printed p. 127, for the Dirichlet wave and its initial data; Proposition 4.1.1, (4.1.9)–(4.1.10), printed p. 129, for the sine modes; and (4.1.13)–(4.1.17), printed pp. 130–131, for their evolution and velocity coefficients. The one-snapshot inverse, its rational-time norm and the irrational-time failure of stability are deductions here from that expansion.
