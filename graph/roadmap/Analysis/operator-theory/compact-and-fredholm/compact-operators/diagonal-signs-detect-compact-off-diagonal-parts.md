# A single diagonal sign detects the essential norm of the off-diagonal part

Let $T$ be bounded on complex $\ell^2(\mathbb N)$, with standard basis $(e_j)$. Let $D$ have diagonal entries $t_j$, the $j$-th coordinate of $Te_j$, and all other entries zero. Write $a=\|T-D\|_{\rm ess}$, where essential norm is distance to the compact operators in operator norm. For $S$ ranging over all diagonal signs, $Se_j=s_j e_j$ with $s_j\in\{-1,1\}$, write $[T,S]=TS-ST$. Then

$$
 \text{some }S\text{ satisfies }\|[T,S]\|_{\rm ess}\ge a,\qquad
 \|[T,S]\|_{\rm ess}\le 2a\quad\text{for every }S.
$$

Both numerical factors are best possible. In particular, $T-D$ is compact if and only if every diagonal sign commutes with $T$ modulo compact operators, that is, $[T,S]$ is compact for every $S$. Testing only signs that are constant off a finite set would not suffice: those commute modulo compact operators with *every* bounded $T$.

## Depends on

- [Diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Calkin Algebra](../../../not-yet-classified/calkin/calkin-algebra.md)

## Proof depends on

- [Compact operators as a closed star ideal](../../../not-yet-classified/calkin/compact-endomorphism-closed-star-ideal.md): commutators of a sign with a compact operator are compact.
- [Finite-rank approximation of compact operators](../finite-rank-approximation-of-compact-operators/exists-finite-rank-approx.md): tail compressions of a compact operator tend to zero in norm.
- [The unit vectors form a Schauder basis of ℓᵖ](../../../banach-spaces/sequence-spaces/schauder-basis-of-p/lp-schauder-basis.md): density of finitely supported vectors, for the choice of coordinate blocks.
- [Coordinates of a diagonal operator on ℓ²](../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md): signs act coordinatewise, for the sign averaging on each block.
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md): sharpness of the lower factor.
- [The unilateral shift operator](../../shift-toeplitz-hankel/unilateral-shift/shift-clm.md): sharpness of the upper factor.

## Expansion

A good expansion links:

- Tail compressions of a compact operator on $\ell^2(\mathbb N)$ tend to zero in norm, $\|Q_nK\|\to0$ for the projections $Q_n$ onto the coordinates after the first $n$ (a special case of Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Lemma 6.9, printed pp. 162–163).
- The essential norm of a bounded operator on $\ell^2(\mathbb N)$ is the limit of the norms of its tail compressions, $\|B\|_{\rm ess}=\lim_n\|Q_nBQ_n\|$.
- For an operator $B$ with zero diagonal on a finite coordinate block, some diagonal sign $U$ on that block satisfies $\|BU-UB\|\ge\|B\|$.

## Sources

- The main result is derived here; the definitions it uses are those of the pages linked under `## Depends on`.
