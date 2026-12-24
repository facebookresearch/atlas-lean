# Recovering initial velocity from one displacement snapshot of an interval wave

Consider $u_{tt}=c^2u_{xx}$ on $(0,L)$, with $c,L>0$, zero displacement at the two endpoints, zero initial displacement, and initial velocity $h\in L^2(0,L)$, for Lebesgue measure. Write $h_n,y_n$ for the coefficients of $h$ and of an observed displacement $y\in L^2(0,L)$ in the orthonormal basis $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $n\ge1$. At time $T>0$ observe the entire displacement $S_Th=u(\cdot,T)$. Here, when $h$ is a finite combination of the $e_n$, $u$ is the solution of class $C^2$ on $[0,L]\times[0,\infty)$; for general $h$, $S_T$ is the extension by continuity of this map from such finite combinations to all of $L^2(0,L)$, with values in $L^2(0,L)$. Put $\omega_n=c\pi n/L$, $\alpha=cT/L$. Measure the data in the space $Y$ of displacements with

$$
 \|y\|_Y^2=\sum_{n\ge1}\omega_n^2|y_n|^2<\infty.
$$

The snapshot has $y_n=h_n\sin(\pi n\alpha)/\omega_n$. Two different regimes follow.

- If $\alpha=p/q$ in lowest terms, the invisible velocities (those with $S_Th=0$) are exactly those supported on the indices divisible by $q$. The range is the closed subspace of $Y$ with $y_{kq}=0$ for all $k\ge1$. For $q\ge2$ inversion on the orthogonal complement of the invisible modes is bounded, with exact norm $1/\sin(\pi/q)$ from $Y$ to $L^2$. If $q=1$, every snapshot is zero.
- If $\alpha$ is irrational, the snapshot determines the velocity uniquely. Its range is dense but not closed in $Y$, and recovery is not bounded even in the $Y$ norm: there are unit velocities with snapshots tending to zero in $Y$.

In either case the visible velocity coefficients are recovered by $h_n=\omega_n y_n/\sin(\pi n\alpha)$ whenever the denominator is nonzero.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)

## Proof depends on

- [Derivative function of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-deriv.md)

## Expansion

A good expansion links:

- a page stating that for initial velocity a finite combination of the $e_n$ the Dirichlet interval wave problem has a unique solution of class $C^2$, whose $n$-th coefficient at time $t$ is $h_n\sin(\omega_nt)/\omega_n$;
- a page stating that the snapshot map $S_T$ extends uniquely to a bounded map from $L^2(0,L)$ into $Y$ with $(S_Th)_n=h_n\sin(\pi n\alpha)/\omega_n$;
- a page stating that $|\sin(\pi np/q)|\ge\sin(\pi/q)$ whenever $p,q$ are coprime and $q\nmid n$;
- a page stating that for irrational $\alpha$ and every $N\ge1$ some $n\le N$ has $|\sin(\pi n\alpha)|<\pi/N$;
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md);
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md);
- [Derivative function of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-deriv.md);
- [Bézout's identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=137), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.1, (4.1.1)–(4.1.3), printed p. 127, for the Dirichlet wave problem on an interval and its initial data, and Proposition 4.1.1, (4.1.9)–(4.1.10), printed p. 129, for the sine modes.

- M. A. Sadybekov and N. A. Yessirkegenov, *Boundary-value problems for wave equations with data on the whole boundary*, Electron. J. Differential Equations 2016, No. 281, pp. 1–2, give the rational-resonance modes and attribute irrational-ratio uniqueness for the rectangle to Bourgin and Duffin. The snapshot formulation, exact range and inverse norm in the rational case, and dense nonclosed range with unbounded inversion in the irrational case are derived here.
