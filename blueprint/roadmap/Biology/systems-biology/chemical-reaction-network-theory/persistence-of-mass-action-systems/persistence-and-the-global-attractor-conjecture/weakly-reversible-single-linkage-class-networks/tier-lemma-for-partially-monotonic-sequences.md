# Tier lemma for partially monotonic sequences

This page concerns a sequence of positive points in $\mathbb{R}^N$ along which some coordinates tend to $0$ or to $\infty$, and a finite set of complexes sorted into tiers by the size of their monomials along the sequence. It asks whether a linear conservation relation exists whose signs and tier behaviour match the sequence.

**Setting.** Let $\mathscr{C}$ be a finite set of vectors in $\mathbb{R}^N$, the complexes. Here $\mathbb{R}^N_{>0}$ is the set of vectors in $\mathbb{R}^N$ with all coordinates positive. For $x\in\mathbb{R}^N_{>0}$ and $y\in\mathscr{C}$, write $x^{y}=x_1^{y_1}\cdots x_N^{y_N}$. Let $x_n\in\mathbb{R}^N_{>0}$, $n=1,2,\dots$, be a sequence, and write $x_{n,i}$ for the $i$-th coordinate of $x_n$. For a real sequence $a_n$, $\liminf_n a_n=\lim_{m\to\infty}\inf_{n\ge m}a_n$ and $\limsup_n a_n=\lim_{m\to\infty}\sup_{n\ge m}a_n$, and $\lim_n a_n$ is its limit, which may be $\infty$.

The sequence $x_n$ is *partially monotonic* if, for each $i$ with $\liminf_n x_{n,i}=0$, the sequence $x_{n,i}$ is nonincreasing, and, for each $j$ with $\limsup_n x_{n,j}=\infty$, the sequence $x_{n,j}$ is nondecreasing. Let $U$ be the set of coordinates $i$ with $\lim_n x_{n,i}=0$, and $V$ the set of coordinates $j$ with $\lim_n x_{n,j}=\infty$.

The complexes are *partitioned into tiers* $T_1,\dots,T_P$ along $x_n$ (by the asymptotic size of $x_n^{y}$) if the $T_i$ are nonempty, pairwise disjoint sets with union $\mathscr{C}$, and there is a constant $C>1$ such that: (i) complexes in the same tier are comparable within a constant factor, that is, if $y,y'\in T_i$ then $C^{-1}x_n^{y}\le x_n^{y'}\le C\,x_n^{y}$ for all $n$; and (ii) higher tiers dominate lower ones, that is, if $y\in T_i$ and $y'\in T_{i+m}$ with $m\ge1$ then $x_n^{y}/x_n^{y'}\to\infty$ as $n\to\infty$. So $T_1$ is the highest tier.

For $w\in\mathbb{R}^N$, its *positive support* is $\{i: w_i>0\}$ and its *negative support* is $\{i: w_i<0\}$. A vector $w\in\mathbb{R}^N$ is a *conservation relation that respects* $(U,V,\{T_i\})$ if the positive support of $w$ is exactly $U$, its negative support is exactly $V$, and $w\cdot(y-y')=0$ whenever $y,y'$ lie in the same tier.

**Lemma.** Let $x_n\in\mathbb{R}^N_{>0}$ be a partially monotonic sequence with some coordinate tending to $0$ or $\infty$, let $U$ and $V$ be the sets of coordinates tending to $0$ and to $\infty$, and let the complexes be partitioned into tiers $T_1,\dots,T_P$ along $x_n$. Then there is a conservation relation $w\in\mathbb{R}^N$ that respects $(U,V,\{T_i\})$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The result is proved via a Stiemke-type alternative.

## Sources

- David F. Anderson, "Boundedness of trajectories for weakly reversible, single linkage class reaction systems", Journal of Mathematical Chemistry 49 (2011), 2275–2290, <https://doi.org/10.1007/s10910-011-9886-4>; numbering as in arXiv:1104.4992: Theorem 3.9.
