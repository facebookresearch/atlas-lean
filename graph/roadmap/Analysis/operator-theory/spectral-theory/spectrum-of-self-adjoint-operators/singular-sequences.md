# Singular sequences and the essential spectrum of a self-adjoint operator

Let $T$ be a bounded self-adjoint operator on a complex Hilbert space $H$. Its [essential spectrum](../../compact-and-fredholm/calkin-algebra-and-essential-spectrum/essential-spectrum/essential-spectrum.md) is the spectrum of its class modulo compact operators. For $\lambda\in\mathbb C$, the following conditions are equivalent:

1. $\lambda$ belongs to the essential spectrum of $T$.
2. There are unit vectors $x_n$ such that $\|(T-\lambda I)x_n\|\to0$ and $x_n\rightharpoonup0$ (weak convergence to zero: their scalar products with each fixed vector tend to zero).
3. There are unit vectors with the same residual tending to zero and with **no norm-convergent subsequence**.
4. $\lambda\in\sigma(T)$ and $\lambda$ is not an isolated eigenvalue with finite-dimensional eigenspace.

No separability of $H$ is required. In the [ordinary approximate-eigenvector criterion](../approximate-point-spectrum/mem-spectrum-iff-is-approximate-eigenval-2.md) a constant sequence of unit eigenvectors is allowed. It cannot certify (2): it has not escaped even a single direction. For example, for a rank-one orthogonal projection on an infinite-dimensional space, $1$ is an isolated simple eigenvalue and $0$ is an isolated eigenvalue of infinite multiplicity. Only $0$ is essential.

## How to recognise a singular sequence

Put $A=T-\lambda I$. A weakly null unit sequence cannot have a norm-convergent subsequence: its limit would have to be both zero and of norm one. Conversely, from the sequence in (3) extract a weakly convergent subsequence, say $x_n\rightharpoonup x$. This uses only the separable closed span of this particular sequence: diagonal extraction on a countable orthonormal basis gives convergent coordinates, Bessel's inequality bounds the sum of squares of the limits by one, and the uniform norm bound extends convergence from finite sums to the closed span. Orthogonal projection of a test vector onto the span gives weak convergence in $H$ as well. Since $A$ is weakly continuous, $Ax=0$. The numbers $\|x_n-x\|$ are eventually bounded away from zero, or a further subsequence would converge in norm. Subtract $x$ and divide by these norms to get (2). This equivalence of the two sequence conditions does not use self-adjointness.

## The inverse modulo compact operators

If $\lambda$ is outside the essential spectrum, [invertibility in the quotient](../../compact-and-fredholm/calkin-algebra-and-essential-spectrum/essential-spectrum/not-mem-essential-spectrum-iff-is-unit.md) gives a bounded $B$ with $BA=I+K$ for some compact $K$. Compact operators send weakly null bounded sequences to norm-null sequences: any subsequence staying away from zero would have a norm-convergent image subsequence, whose weak limit must be zero. Thus (2) would give $x_n=BAx_n-Kx_n\to0$, impossible for unit vectors.

Conversely, suppose there is no sequence as in (2). A nonreal $\lambda$ is already in the resolvent by self-adjointness, so assume $\lambda$ is real. The kernel $N=\ker A$ is finite dimensional, or an orthonormal sequence in it would satisfy (2) by Bessel's inequality. On $N^\perp$ there must be a constant $c>0$ with $\|Ay\|\ge c\|y\|$. Otherwise choose unit vectors there with $Ay_n\to0$; a weak subsequential limit (by the preceding argument) must lie in both $N^\perp$ and $N$, giving (2). The bound makes $A(N^\perp)$ closed by the Cauchy criterion. Its closure is all of $N^\perp$, since $(\operatorname{ran} A)^\perp=\ker A^*=N$ and $A(H)=A(N^\perp)$. Invert the restriction on $N^\perp$ and set the inverse to zero on $N$. This gives $BA=AB=I-P_N$, with $P_N$ [finite rank and therefore compact](../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md). The class of $B$ is the two-sided inverse in the quotient. This proves (1) iff (2).

## Which spectral points are left out?

Under the same no-sequence assumption, if $N=0$ the preceding inverse is an actual inverse. If $N\ne0$, $T$ acts as $\lambda I$ on $N$ and $T-\lambda I$ is invertible on $N^\perp$. Invertibility is open there, so in a punctured neighbourhood of $\lambda$ both blocks of $T-zI$ are invertible. Thus $\lambda$ is an isolated eigenvalue of finite multiplicity.

In the other direction an ordinary resolvent point has a fortiori an inverse modulo compacts. At an isolated spectral point, take on the compact spectrum the **continuous** function equal to $(t-\lambda)^{-1}$ for $t\ne\lambda$ and zero at $\lambda$. Its [continuous functional calculus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean) gives an operator $B$ with $AB=BA=I-P$, where $P=\mathbf1_{\{\lambda\}}(T)$. The indicator too is continuous on this spectrum. We have $AP=0$ and $I-P=BA$, so $P$ projects exactly onto $N$. If $N$ is finite dimensional this again gives an inverse modulo compact operators. This proves (4). In finite dimension the conclusion gives empty essential spectrum, as it should.

The two-sided inverse is important. For instance the isometry $S:e_n\mapsto e_{2n}$ on $\ell^2(\{1,2,\ldots\})$ has no approximate zero eigenvectors, yet its class has no right inverse. Indeed projecting $SB-I$ onto the odd coordinates gives minus the projection onto that infinite-dimensional space, which is not compact. Thus this identification with the Calkin spectrum cannot be asserted for an arbitrary bounded operator. For self-adjoint compact perturbations the [invariance already proved in the quotient](../../compact-and-fredholm/calkin-algebra-and-essential-spectrum/essential-spectrum/essential-spectrum-add-compact.md) is also visible from (2): the same weakly null sequence still works.

## Depends on

- [Spectrum in the Calkin quotient](../../compact-and-fredholm/calkin-algebra-and-essential-spectrum/essential-spectrum/essential-spectrum.md)
- [Approximate eigenvalue](../approximate-point-spectrum/is-approximate-eigenvalue.md)

## Proof depends on

- [Invertibility of the shifted Calkin class](../../compact-and-fredholm/calkin-algebra-and-essential-spectrum/essential-spectrum/not-mem-essential-spectrum-iff-is-unit.md)
- [Compact operators send weakly null sequences to norm-null sequences](../../compact-and-fredholm/complete-continuity-of-compact-operators/tendsto-apply-of-is-compact-operator-of-2.md)
- [Finite-rank operators are compact](../spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md)

## Sources

- Frédéric Paulin, *Compléments de théorie spectrale et d'analyse harmonique* (2018–2019), [§1.6, Proposition 1.48 and Lemma 1.49, pp.58–60](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=58) (the no-convergent-subsequence criterion and the discrete spectrum), [E.42(3–4), p.143](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=143) and [its solution, pp.179–180](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=179) (weak-null criterion). These passages use sequence definitions, not the Calkin quotient.
- P. A. Fillmore, J. G. Stampfli and J. P. Williams, [*On the essential numerical range, the essential spectrum, and a problem of Halmos*, §1, Corollary 1 (Atkinson's theorem), p.181](https://acta.bibl.u-szeged.hu/14354/1/math_033_fasc_003_004_179-192.pdf#page=3): a bounded operator is Fredholm (closed range, finite-dimensional kernel and cokernel) exactly when its class modulo compact operators is invertible. Their standing hypothesis is a separable infinite-dimensional complex Hilbert space; their Theorem 1.1(7) tests only a **left** inverse. For arbitrary Hilbert spaces see Yuguang Bai, [*Fredholm Operators and Atkinson’s Theorem*, Proposition 1 and Theorem 3](https://www.uwo.ca/math/faculty/khalkhali/files/Fredholm.pdf): a bounded $A$ is Fredholm exactly when some bounded $B$ makes both $BA-I$ and $AB-I$ compact. The proof above constructs this inverse modulo compacts directly for the self-adjoint shift.
