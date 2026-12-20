# Roots and continuous embeddings of an isometry

Let $V$ be a linear isometry on a nonzero separable **complex** Hilbert space $H$. Put $E=H\ominus VH$, $d=\dim E$, and $H_u=\bigcap_{k\ge0}V^kH$. Write $U=V|_{H_u}$ for its unitary part. The orthogonal complement $H_s=H_u^\perp$ is the closed orthogonal sum of the levels $V^k E$, $k\ge0$.

**Discrete roots.** A contraction is a bounded operator of norm at most one. For $m\ge2$, a contraction $R$ with $R^m=V$ exists exactly when $d$ is a finite multiple of $m$ (zero included) or is infinite. Every such $R$ is an isometry and reduces the same splitting $H=H_u\oplus H_s$ (both spaces are invariant for $R$ and $R^*$). All roots on the two summands can be chosen independently:

- On $H_u$, fix a bounded self-adjoint logarithm in the Borel calculus of $U$, written $U=e^{iB}$. For $\omega=e^{2\pi i/m}$, the roots are exactly $e^{iB/m}\sum_{j=0}^{m-1}\omega^j P_j$, where the $P_j$ are mutually orthogonal projections commuting with $U$ and summing to $I_{H_u}$. Some may be zero. They need not be scalar-valued functions of $U$.
- On $H_s$, split $E=E_0\oplus\cdots\oplus E_{m-1}$ orthogonally into equal-dimensional spaces. Choose unitary identifications $J_j:E_0\to E_j$ with $J_0$ the identity. For $e\in E_0$ the root sends $V^k J_j e$ to $V^k J_{j+1}e$ for $j<m-1$, and $V^k J_{m-1}e$ to $V^{k+1}e$. If $E=0$ there is no shift summand.

**Time-one embeddings.** A time-one embedding of $V$ is a strongly continuous semigroup of contractions $T(t)$, $t\ge0$, on this same $H$ with $T(1)=V$. One exists if and only if $d=0$ or $d=\infty$, and every one consists of isometries. For a nonzero separable complex Hilbert space $F$, the right-translation semigroup on $L^2([0,\infty);F)$ is $(S_F(t)f)(x)=f(x-t)$ for $x\ge t$ and $(S_F(t)f)(x)=0$ for $x<t$; its multiplicity is $\dim F$. When $d=\infty$ there is a unitary $\Gamma:L^2([0,\infty);F)\to H_s$ with $\Gamma S_F(1)\Gamma^{-1}=V|_{H_s}$, and for each such $\Gamma$, with $B$ as in the first bullet, $T_F(t)=e^{itB}\oplus\Gamma S_F(t)\Gamma^{-1}$ on $H_u\oplus H_s$ is a time-one embedding of $V$. Two semigroups $T,T'$ on $H$ are unitarily equivalent when a single unitary $W$ on $H$ satisfies $WT(t)=T'(t)W$ for all $t\ge0$. If $\dim F\ne\dim F'$, then $T_F$ and $T_{F'}$ are not unitarily equivalent, although both have time-one operator $V$. So for $d=\infty$ there are pairwise unitarily inequivalent embeddings of every multiplicity $1,2,\ldots,\aleph_0$.

**What a finite test can see.** Isometries of different defect dimensions on $H$ have operator-norm distance exactly two. In particular every nonembeddable isometry is distance two from every embeddable isometry. Nevertheless for any isometry $V$, finitely many vectors and finitely many words in the two symbols $V,V^*$, a single embeddable isometry $W$ on $H$ gives *exactly* the same vectors when the corresponding words in $W,W^*$ are applied. The test vectors need not be finitely supported in any predetermined basis.

## Depends on

- [Wandering subspace of an isometry](wandering-sub.md)
- [Residual subspace of an isometry](residual-sub.md)
- [Adjoint of a bounded operator between Hilbert spaces](../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Multiplication representation of a bounded normal operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md), for the Borel calculus of $U$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md), for $e^{iB/m}$ and $e^{itB}$.
- [Unilateral shift operator](../../shift-toeplitz-hankel/unilateral-shift/is-shift.md)
- [Strongly continuous semigroups of operators](../invariant-subspaces-and-orbits/chaotic-semigroups-and-operators/is-czero-semigroup.md)

## Proof depends on

- [Finite Wold decomposition](exists-wold-decomposition.md)
- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md)

## Expansion

- The full Wold decomposition $H=H_u\oplus\bigoplus_{k\ge0}V^kE$, with $H_u$ reducing $V$ and $V|_{H_u}$ unitary.
- The commutant property of the Borel calculus: an operator commuting with a unitary $U$ commutes with every bounded Borel function of $U$.
- The level-by-level form of the $m$th roots of a pure isometry, and the divisibility condition on its defect.
- The right-translation semigroup on $L^2([0,\infty);F)$ is strongly continuous and isometric, and its time-one operator is a pure isometry with wandering space $L^2([0,1);F)$.
- Pure isometries whose wandering spaces have equal dimension are unitarily equivalent.
- The vectors $g$ with $S_F(t)^*g=e^{-t}g$ for all $t\ge0$ are exactly $g(x)=e^{-x}v$, $v\in F$.
- Range projections of uniformly bounded-below operators depend norm-continuously on the operator, and orthogonal projections at distance less than one have ranges of equal dimension.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=157), §5.1, Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group obtained by exponentiating a self-adjoint operator. The main result is derived here.
