# A unit-ideal pair has a two-prime arithmetic representative

Let $A=\mathcal O_F$, let $p$ be a prime, and write $n=v_p(|\mu(F)|)$. Every unimodular pair $(a,b)$ over $A$ is equivalent for the unit-ideal elementary relation to $(a_1,b_1)$ with $a_1A=P_1P_2$, distinct primes $P_i$ not over $p$, and $N(P_i)\not\equiv1\pmod{p^{n+1}}$.

## Proof sketch

Use the smaller principal ideal $p^{n+1}A$ to obtain a pair with $a'\equiv1$ and $b'\equiv0$ modulo it. If $b'=0$, a permitted second-coordinate change makes it nonzero. Since $F$ lacks a primitive $p^{n+1}$-th root, infinitely many primes have norm not1 modulo $p^{n+1}$. Choose $P_1$ avoiding $b'$. In the signed progression theorem also exclude $P_1$, so $P_2
e P_1$. The signed progression theorem gives $a_1\equiv a'\pmod{b'A}$ with $a_1A=P_1P_2$, $P_2\ne P_1$, and $a_1$ totally positive. Norm congruence gives $N(a_1)\equiv1$ modulo $p^{n+1}$. Since $N(P_1)N(P_2)=N(a_1)$ and the first factor is not1, neither is the second. Congruence $a_1\equiv1\pmod p$ excludes primes over $p$.

## Depends on

- [Relative unimodular pairs](../../relative-unimodular-pairs.md)
- [Relative elementary equivalence of unimodular pairs](../../relative-elementary-pair-equivalence.md)

## Proof depends on

- [A relative pair has a representative modulo a smaller principal ideal](../../principal-stricter-ideal-pair-representative.md)
- [The number-field root count controls its p-power roots](../prime-approximation-inputs/number-field-roots-of-unity-cyclic-count.md)
- [Infinitely many cyclotomic primes have norm not one modulo m](../prime-approximation-inputs/cyclotomic-primes-with-norm-noncongruence.md)
- [A prime times a prescribed ideal has a signed progression generator](../prime-approximation-inputs/prime-ideal-generator-in-prescribed-class-and-progression.md)
- [A field norm preserves congruence to one modulo an integer](../prime-approximation-inputs/field-norm-one-congruence.md)
- [The integral norm agrees with the field norm](../prime-approximation-inputs/integral-field-norm-comparison.md)
- [Absolute norm of an ideal](../../../../dedekind-domains/ideal-absolute-norm.md)
- [The absolute norm of a principal ideal](../../../../dedekind-domains/ideal-absolute-norm-principal.md)
- [Elementary pair moves preserve relative unimodularity](../../elementary-pair-moves-preserve-unimodularity.md)
- [A number field has a finite place above each rational prime](finite-place-above-a-rational-prime.md)
- [Finitely many primes contain a nonzero ideal](../../../../dedekind-domains/prime-factorization-of-fractional-ideals/finite-set-of-is-prime-and-le.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem3.2, printed pp.72–73, specialized to the unit ideal and ring of integers; no localized norm-congruence hypothesis is used.
