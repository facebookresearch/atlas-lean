# Dense-torus and boundary-neighborhood trivializations glue

In KR§7A assume the action lattice map $\psi:L\twoheadrightarrow P$ is surjective, k satisfies(dagger), and every finite projective $A^{D(P)}$-module is extended from k. Let E be finite projective equivariant over A and F finite projective equivariant over k. If E and A tensor F are equivariantly isomorphic on the dense torus U=X minus Y and on $V=Spec(A[h^{-1}])$ with invariant h congruent1 modulo the boundary ideal J, then $E\simeq A\otimes_kF$ equivariantly on X.

## Proof sketch

Under assumed(dagger), decompose F into finitely many character weight-space direct summands; each is projective over k, hence free, and choose a weight basis. Surjectivity of $\psi:L\to P$ supplies invertible torus monomials $d_i$ of the corresponding weights. With $D=\operatorname{diag}(d_i)$, untwist the weighted transition $\Phi$ to $D\Phi D^{-1}$ on the constant-weight bundle. KR7.6 descends THIS conjugated transition to an endomorphism on the uniform quotient; the raw weighted transition is not directly descended. Factor the quotient transition as $f_2f_1$. For $P_1=p^*f_2\in GL_m(A^G[h^{-1}])$, choose $s\ge0$ with $P=h^sP_1\in M_m(A^G)$. KR7.3 provides $\widetilde P_N\in GL_m(A^G)$ whose off-diagonal entries in $P\widetilde P_N$ lie in $J^N$, using boundary invertibility and toric retractions. KR6.3 then chooses N large enough that every monomial-ratio factor $d_i^{-1}d_j(P\widetilde P_N)_{ij}$ is in A. Only after these denominator controls conjugate back to the factors $\theta_1=D^{-1}\widetilde P_N^{-1}p^*f_1D$ and $\theta_2=D^{-1}h^{-s}P\widetilde P_ND$, which extend to the two required opens. Adjust the two trivializations by these factors and glue.

## Depends on

## Proof depends on

- [Character grading and diagonalizable equivariant modules agree](character-graded-modules-equivariant.md)

## Expansion

- Expand the generic(dagger) weight decomposition via character projection, the monomial untwist D and uniform quotient descent KR7.6, the quotient projective gluing/factorization, KR7.3 off-diagonal approximation with its boundary-invertibility/toric-retraction hypotheses, and KR6.3 monomial denominator bound for the boundary ideal J. Do not descend the raw weighted transition or omit those controls.

## Sources

- A.Krishna and C.Ravi, Equivariant vector bundles, their derived category and K-theory on affine schemes, Ann.K-Theory 2 (2017), 235–275, DOI 10.2140/akt.2017.2.235 — [source edition](https://msp.org/akt/2017/2-2/akt-v2-n2-p04-p.pdf), Lemma 7.7 and proof, pp263–264, with Proposition 6.15/Corollary 6.16 and Lemma 7.6.
