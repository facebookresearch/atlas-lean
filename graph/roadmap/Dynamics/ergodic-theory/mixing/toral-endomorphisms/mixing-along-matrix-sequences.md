# Mixing for a sequence of toral endomorphisms

A large matrix can leave a fixed Fourier correlation untouched. To test mixing one must follow each integer frequency, not just the largest entry of the matrix. On the two-torus, for matrices of determinant one, infinitely many returns of a nonzero frequency to a fixed value force the matrices themselves to repeat or to lie on a rational affine ray along a subsequence.

Let $X=\mathbb R^2/\mathbb Z^2$ with Haar probability $m$. For a sequence $M_n\in M_2(\mathbb Z)$ with $\det M_n\ne0$, let $T_n[z]=[M_n z]$. Each observation uses $M_n$ itself, not the composition of the first $n$ maps. Write $e_u([z])=\exp(2\pi i u\cdot z)$ for $u\in\mathbb Z^2$ and $m(f)=\int_X f\,dm$.

## Expansion

1. **Large matrices without mixing.** For $n\ge1$, take $M_n$ with rows $(n,n-1)$ and $(1,1)$. Its determinant is one and its max-entry norm is $n$, but $M_n^{\mathsf T}(0,1)^{\mathsf T}=(1,1)^{\mathsf T}$ for every $n$. Thus the conjugated correlation for those two mean-zero characters is always one.
2. **Integral shear form for a unipotent.** If both eigenvalues of $U\in\mathrm{SL}_2(\mathbb Z)$ are $1$, Cayley–Hamilton gives $(U-I)^2=0$. If $U\ne I$, the rational kernel of $U-I$ is a line. Choose a primitive integer generator and complete it to an oriented integer basis by Bézout's identity. In that basis $U=I+aE_{12}$ for some $a\in\mathbb Z$, where $E_{12}$ has a single $1$ in row $1$, column $2$. The identity has $a=0$.
3. **Two noncommuting unipotents.** Let $U=I+P$ and $V=I+Q$ be noncommuting unipotents in $\mathrm{SL}_2(\mathbb Z)$. The image and kernel of each of $P^{\mathsf T}$ and $Q^{\mathsf T}$ are the same line, and the two lines are distinct: if they agreed, both mixed products would vanish and $U,V$ would commute. For $M_n=U^{-n}V^n$, the frequency $M_n^{\mathsf T}u$ is $u+n(Q^{\mathsf T}-P^{\mathsf T})u-n^2Q^{\mathsf T}P^{\mathsf T}u$. If this polynomial equals a fixed vector for infinitely many $n$, its linear coefficient vanishes. Then $P^{\mathsf T}u=Q^{\mathsf T}u$ lies in both image lines, so it is zero. The intersection of the two kernels is zero as well, ruling out an infinite collision at any nonzero frequency.
4. **A unipotent and a hyperbolic matrix.** Let $U,V\in\mathrm{SL}_2(\mathbb Z)$, with $U=I+P$ unipotent and $V$ hyperbolic, meaning that $V$ has no eigenvalue of modulus one. Then $U^{-n}V^n$ mixes, including when $U=I$. A collision at nonzero integer columns $u,v$ would require $(I-nP^{\mathsf T})u=(V^{\mathsf T})^{-n}v$. The left side has at most linear growth. The matrix $(V^{\mathsf T})^{-1}$ has real expanding and contracting eigenlines, neither of which is rational: an invariant rational line for an integral invertible lattice map has a primitive generator that must map to itself or its negative. Hence $v$ has a nonzero expanding component and the right side grows exponentially in norm. Only finitely many indices can satisfy the collision equation.

## Depends on


- [The torus](../../lax-approximation-theorem/torus.md) with its [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) normalised to mass one.
- [Haar correlations and inverse-fibre averages](haar-correlations-and-inverse-fibres.md): the fixed-matrix action on characters, preservation of Haar probability and the criterion for powers of one matrix.
- [Mixing along a sequence on the two-torus](mixing-for-toral-sequences.md)

## Proof depends on


- [Stone–Weierstrass](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the character polynomials approximate continuous functions uniformly and hence span a dense subspace of $L^2(m)$.
- [Cayley–Hamilton](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/cayley-hamilton-theorem/aeval-self-charpoly.md): a two-dimensional unipotent matrix satisfies $(U-I)^2=0$. For a primitive column $(a,b)^{\mathsf T}$, integers $r,s$ with $ar+bs=1$ give the complementary column $(-s,r)^{\mathsf T}$.
- [Finite Fourier collisions characterize toral sequence mixing](finite-fourier-collisions.md)
- [Integral shear form for a fixed frequency collision](fixed-frequency-shear-form.md)
- [Repetition and rational affine rays obstruct toral mixing](nonmixing-affine-rays.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §14.1, Exercise E.110 C(1–4), p. 408; §14.2, pp. 413–416. C(2) tests correlations on the two-torus by pairs of integer frequencies (p. 413); C(3–4) concern determinant-one matrices. The Haar probability and Fourier signs follow §4.1, pp. 101–102.
