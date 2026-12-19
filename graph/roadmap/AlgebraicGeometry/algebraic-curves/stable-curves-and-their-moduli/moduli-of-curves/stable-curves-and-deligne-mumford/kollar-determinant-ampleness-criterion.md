# Kollár’s determinant ampleness criterion for complete moduli

**Theorem (Kollár, Theorem 2.6, p. 241).** Fix an algebraically closed field. Let $M$ be the coarse moduli algebraic space of an open class of $\mathbb Q$-polarized projective $S_2$ schemes with fixed Hilbert function. A $\mathbb Q$-polarization is a reflexive sheaf, invertible in codimension one, with an ample invertible positive reflexive power. Write $L^{[t]}=(L^{\otimes t})^{\vee\vee}$ for the $t$th reflexive power. The Hilbert function of a polarized object $(X,L)$ is $t\mapsto\chi(X,L^{[t]})$ (§§2.1.1, 2.1.4, pp. 237–238). Openness means that, in a flat family whose reflexive powers are flat over the base and commute with restriction to fibers, a polarized fiber in the class has an open neighborhood in the base over which all polarized fibers belong to the class (§2.1.2, p. 237). Assume the following:

- The moduli functor is separated: an isomorphism of the polarized generic fibers of two families over a discrete valuation ring extends over that ring (§2.1.5, p. 238).
- The functor admits a choice of polarization $L$ on each family that leaves the underlying family unchanged, gives isomorphic polarized families on equivalent inputs, and commutes with base change (§2.3, pp. 239–240). Two polarized families $(X,L)$ and $(X',L')$ over $S$ are equivalent if there is an $S$-isomorphism $u:X\to X'$ such that $(u^*L')|_{X_s}\cong L|_{X_s}$ for every point $s\in S$ (§2.1.3, pp. 237–238).
- The automorphism groups of the polarized objects are finite and reduced (§2.1.10, p. 239).
- There is a uniform bound $k_0$ such that for every family $f:X\to C$ over a smooth complete curve, the pushforward $f_*(L^{[k]})$ for the chosen polarization is semipositive for $k>k_0$ (§2.4, p. 240). Semipositivity means that every quotient bundle after pullback along a morphism from a smooth complete curve has nonnegative degree (Notation and conventions (3), p. 237).

For each complete subspace $Z\subseteq M$, the rational determinant line bundle $\lambda_k$ on $Z$ is ample for all sufficiently large $k$. The bound on $k$ is chosen for $Z$ (Theorem 2.6, p. 241, and §2.9, p. 243). For a family with structure morphism $f:X\to S$ and chosen polarization $L$, the determinant in question is $\det f_*(L^{[k]})$. For descent, restrict the functor to a finite-type open neighborhood of $Z$ in $M$, over which it is bounded (Proposition 2.7, p. 241). The action of $\operatorname{Aut}(X,L)$ on $\det H^0(X,L^{[k]})$ for a polarized object $(X,L)$ factors through a finite quotient because the automorphism group is finite. Under these boundedness and finite-action conditions, a sufficiently divisible positive tensor power of the family determinant descends to a line bundle on the coarse space of the restricted functor. This defines a rational line bundle there, whose restriction to $Z$ is the class in the theorem (§2.5, pp. 240–241). In particular, $M$ is projective if the functor is also bounded and complete. Boundedness means that one finite-type family contains representatives of all geometric isomorphism classes, and completeness means that an object over the fraction field of a discrete valuation ring extends after a finite base change (§§2.1.6, 2.1.8, pp. 238–239).

The proof works on a finite surjective cover carrying a family. For sufficiently large embedding exponent $k$ and equation degree $j$, the kernel of the fiberwise multiplication map from the $j$th symmetric power of the embedding sections to the sections of the $kj$th power records the degree-$j$ equations of the embedded fiber. Those equations recover its support, giving the finite-fiber condition for the classifying map used in the ampleness lemma (§2.9, p. 243).

## Depends on

- [Categorical and coarse moduli spaces of algebraic stacks](../../../../algebraic-stacks/moduli-and-stack-cohomology/categorical-and-coarse-moduli-spaces.md)

## Proof depends on

- [Kollár’s finite cover carrying a moduli family](kollar-finite-family-cover.md)

## Sources

- J. Kollár, *Projectivity of complete moduli*, J. Differential Geom. 32 (1990), Notation and conventions (3), p. 237; §§2.1, 2.3–2.5, pp. 237–241; Theorem 2.6 and Proposition 2.7, p. 241; and §2.9, p. 243, [https://doi.org/10.4310/jdg/1214445046](https://doi.org/10.4310/jdg/1214445046).
