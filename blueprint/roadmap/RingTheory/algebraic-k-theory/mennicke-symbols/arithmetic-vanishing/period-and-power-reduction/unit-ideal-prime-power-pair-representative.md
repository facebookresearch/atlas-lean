# A unit-ideal pair has a prime-power second coordinate representative

Let $A=\mathcal O_F$, let $p$ be a prime, $n\ge1$, and suppose $\mu_{p^n}\subseteq F$. Every unimodular pair $(a,b)$ is equivalent for the unit-ideal elementary relation over $A$ to $(a_1,c^{p^n})$ for some $a_1,c\in A$.

## Proof sketch

Put $m=p^n$. Work throughout with the unit ideal, so both elementary coefficients are unrestricted. First arrange $a'\equiv1\pmod{pA}$; a zero or unit-coordinate case reduces to $(1,0)$. Choose a place $P_0$ over $p$, and local units $u\in U_{P_0}(1)$ and $v\in U_{P_0}$ with $(u,v)_{P_0,m}$ primitive. Intersect every specified norm coset with the integral units; local norm-unit coset openness supplies the required open local subgroup. Prime approximation chooses a totally positive principal prime generator $b_1\equiv b'\pmod{a'A}$, unit at the places over $p$, and lying at $P_0$ in $v\operatorname{Nm}(F_{P_0}(u^{1/m})^\times)$. Thus $g=(u,b_1)_{P_0,m}$ is primitive. Let $z=(a',b_1)_{b_1A,m}$ and choose $i$ with $g^i=z^{-1}$. A second prime approximation gives a totally positive principal prime $a_1\equiv a'\pmod{b_1A}$: at $P_0$ its norm coset is $u^i$ for the radical extension of $b_1$, and at the other places over $p$ it lies in that norm group. The symbols of $(a_1,b_1)$ are $z$ at $b_1A$, $z^{-1}$ at $P_0$, and1 at all places except $a_1A$. Product reciprocity makes the remaining symbol1. Antisymmetry and the tame formula then make $b_1$ an $m$-th power modulo $a_1A$. Lift a root $c$; the two congruences are the permitted unit-ideal moves giving $(a_1,c^m)$.

## Depends on

- [Relative unimodular pairs](../../relative-unimodular-pairs.md)
- [Relative elementary equivalence of unimodular pairs](../../relative-elementary-pair-equivalence.md)

## Proof depends on

- [A relative pair has a representative modulo a smaller principal ideal](../../principal-stricter-ideal-pair-representative.md)
- [A unit residue makes a unimodular pair elementary trivial](../../unit-residue-pair-is-elementarily-trivial.md)
- [Principal primes with local congruence and sign conditions](../prime-approximation-inputs/principal-prime-with-local-congruence-conditions.md)
- [A principal unit admits a primitive local-symbol value on units](../local-norm-residue-symbols/principal-unit-primitive-local-symbol-value.md)
- [Norm cosets preserve local-symbol values](../local-norm-residue-symbols/norm-cosets-preserve-local-symbol-values.md)
- [Tame evaluation with a unit first argument](../local-norm-residue-symbols/tame-unit-first-local-symbol-formula.md)
- [The local norm-residue symbol is antisymmetric](../local-norm-residue-symbols/local-symbol-antisymmetry.md)
- [The product of the local norm-residue symbols is one](../local-norm-residue-symbols/global-product-of-local-norm-residue-symbols.md)
- [The finite-field power residue kernel is the power subgroup](../field-and-norm-inputs/finite-field-power-residue-kernel.md)
- [Local class field theory: the local Artin map](../../../../../NumberTheory/p-adic-numbers/local-class-field-theory.md)
- [A number field has a finite place above each rational prime](finite-place-above-a-rational-prime.md)
- [Elementary pair moves preserve relative unimodularity](../../elementary-pair-moves-preserve-unimodularity.md)
- [Local norm groups give open unit cosets](../prime-approximation-inputs/local-norm-unit-coset-openness.md)
- [Archimedean norm-residue symbols](../local-norm-residue-symbols/archimedean-norm-residue-symbol.md)
- [Prime-to-residue-characteristic roots of unity reduce injectively](../field-and-norm-inputs/tame-roots-of-unity-reduce-injectively.md)
- [Finitely many primes contain a nonzero ideal](../../../../dedekind-domains/prime-factorization-of-fractional-ideals/finite-set-of-is-prime-and-le.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Finite completion base change](../../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/completion-tensor-product-alg-equiv.md), for the finite-dimensional completion over $\mathbb Q_p$, using finite base change and the surjective projection to a completion factor

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem3.5, unit ideal, printed pp.74–77; explicit derived local-generator/prime-approximation route retaining every actual reciprocity input.
