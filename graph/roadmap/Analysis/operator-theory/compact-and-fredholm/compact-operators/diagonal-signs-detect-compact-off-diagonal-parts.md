# A single diagonal sign detects the essential norm of the off-diagonal part

Let $T$ be bounded on complex $\ell^2(\mathbb N)$, with standard basis $(e_j)$. Let $D$ have diagonal entries $t_j$, the $j$-th coordinate of $Te_j$, and all other entries zero. Write $a=\|T-D\|_{\rm ess}$, where essential norm is distance to the compact operators in operator norm. For $S$ ranging over all diagonal signs, $Se_j=s_j e_j$ with $s_j\in\{-1,1\}$, write $[T,S]=TS-ST$. Then

$$
 \text{some }S\text{ satisfies }\|[T,S]\|_{\rm ess}\ge a,\qquad
 \|[T,S]\|_{\rm ess}\le 2a\quad\text{for every }S.
$$

Both numerical factors are best possible. In particular, $T-D$ is compact if and only if every diagonal sign commutes with $T$ modulo compact operators, that is, $[T,S]$ is compact for every $S$. Testing only signs that are constant off a finite set would not suffice: those commute modulo compact operators with *every* bounded $T$.

## Depends on

- [Diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Calkin Algebra](../calkin/calkin-algebra.md)

## Proof depends on

- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md): commutators of a sign with a compact operator are compact.
- [The unit vectors form a Schauder basis of ℓᵖ](../../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md): density of finitely supported vectors in $\ell^2$.
- [Coordinates of a diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md): coordinatewise action of $D$, $S$ and coordinate projections.
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md): a diagonal sign has norm $1$.
- [The essential norm from orthonormal coordinate tails](../finite-rank-approximation-of-compact-operators/essential-norm-from-orthonormal-coordinate-tails.md): $\|Q_nXQ_n\|$ is nonincreasing with limit $\|X\|_{\rm ess}$.
- [A diagonal sign whose commutator dominates a zero-diagonal matrix](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/a-diagonal-sign-whose-commutator-dominates-a-zero-diagonal-matrix.md): the sign chosen on each coordinate block.
- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md): compactness of the finite-rank commutator with the finitely supported part of the sign.
- The norm of a block-diagonal operator is the supremum of the norms of its blocks (plain text).
- For real vectors $x,y$, the matrix $xy^{\mathsf T}-yx^{\mathsf T}$ has norm $\sqrt{|x|^2|y|^2-(x\cdot y)^2}$ (plain text).
- [The unilateral shift operator](../../shift-toeplitz-hankel/unilateral-shift/shift-clm.md): sharpness of the upper factor with alternating signs.

## Expansion

- Formalize the statement, derived here.

## Sources

- The main result is derived here; the definitions it uses are those of the pages linked under `## Depends on`.
