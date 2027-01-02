# A uniform upper bound on the number of dynamically irreducible quadratic families

Let $q$ be an odd prime power and let $r\ge 2$ be an integer. Consider an $r$-element subset $S$ of the degree-two polynomials in $\mathbb F_q[X]$. Its members have the form $aX^2+bX+c$, with $a\ne 0$; there is no requirement that $a=1$.

Call $S$ **dynamically irreducible** if, for every $n\ge 1$ and every choice of $f_1,\ldots,f_n\in S$, the formal polynomial $f_1\circ\cdots\circ f_n$ is irreducible over $\mathbb F_q$. The first letter is the outermost polynomial, and the same member of $S$ may occur more than once in a word.

Write $\operatorname{DI}_q(r)$ for the number of such sets $S$. The $r$ members of a set are distinct, and a reordering of them does not give another set. Different subsets are counted separately, even if one is obtained from another by a change of coordinates.

**Theorem (Gómez-Pérez–Mérai–Shparlinski).** There is a real function $\varepsilon(q)$ tending to zero as $q$ tends to infinity through odd prime powers such that, for every sufficiently large $q$ and every integer $r\ge 2$,

$$
\operatorname{DI}_q(r)\le q^{\,r(3/2+\varepsilon(q))+2}.
$$

The same $\varepsilon(q)$ works for all $r$; the additive $2$ in the exponent is outside the factor $r$.

## Depends on


- [The Galois field with pⁿ elements](../../../../../FieldTheory/finite-fields/finite-field-existence.md) supplies the coefficient field of odd order, and [Polynomials in one variable over a semiring](../../polynomial-ring.md) supplies the formal polynomial ring.
- [Composition of regular functions](../../../polynomial-maps-between-affine-spaces/comp.md) specializes to univariate substitution; [Irreducible elements in a monoid](../../../../divisibility-and-gcd/irreducible-elements.md) gives the factorization condition in the multiplicative monoid of that polynomial ring.
- [Dynamic irreducibility of a quadratic family](dynamically-irreducible-quadratic-family.md)
- [The finite-subset count of dynamically irreducible quadratic families](quadratic-family-count.md)

## Proof depends on


- Lemma 2.2 (v2, p. 4) shows that applying $T_a(f)(X)=f(aX)/a$ to every member, for a common $a\in\mathbb F_q^\times$, preserves dynamic irreducibility in both directions and allows a chosen member to be made monic.
- In §4, (4.1) counts candidates for a further quadratic by its values at three distinct arguments, and (4.2) combines this count with the exceptional families to bound the possibilities with a distinguished monic member.
- Section 5 recovers unrestricted families from the normalized ones with at most $q-1$ choices of the common scaling for each normalized family.
- [Common scaling preserves dynamic irreducibility](family-scaling-invariance.md)
- [Reduction of the family count to sets with a monic member](monic-member-count-reduction.md)

## Expansion

Use the finite-subset definition of $\operatorname{DI}_q(r)$. For (4.1), show that pairing a monic member with a member outside its exceptional set yields three distinct critical images from words of length at most three. Justify over odd prime powers that every further member sends those three points into the admissible nonsquare-test set $\Gamma$. A square-root bound for a set $\Gamma$ defined by a short test does not hold in general: with $m=o(\log q)$ independent word conditions, the main term of the character-sum count is $q/2^m$. Instead prove a uniform per-member candidate estimate, at most $q^{3/2+\eta(q)}$ candidates for each further member with $\eta(q)\to 0$ uniformly over eligible pairs, for a test length that is still to be justified. Prove that evaluation at three distinct field elements determines a quadratic, so that it suffices to count the admissible triples of values. For (4.2), establish the single-polynomial counts for monic and unrestricted quadratics and the $O(q)$ bound, with an absolute constant, for the exceptional set: scalar multiples of the monic member, its §2 equivalence class, and members whose pair with it has at most two joint critical images. Combine the case in which all other members are exceptional with the case in which some member lies outside that set to bound the number of unordered families containing a monic member. Apply the scaling comparison and absorb the counting losses into a single exponent error tending to zero with $q$, with both that error and the threshold in $q$ independent of $r$.

## Related results

- A uniform bound for the joint critical images of monic quadratics bounds the number of field elements reached from the critical values of a single monic family, not the number of families.
- A translated family of quadratics with irreducible compositions constructs a particular dynamically irreducible family over a specified extension field.

## Sources

- Domingo Gómez-Pérez, László Mérai and Igor E. Shparlinski, [*On the complexity of exact counting of dynamically irreducible polynomials*](https://doi.org/10.1016/j.jsc.2019.06.001), *Journal of Symbolic Computation* **99** (2020), 231–241; Zbl 1479.11206. Locators for [arXiv:1706.04392v2](https://arxiv.org/pdf/1706.04392v2): definitions on pp. 1–2, the uniformity convention and Theorem 1.3 on p. 3, Lemma 2.2 on p. 4, and equations (4.1)–(4.2) and the proof in §5 on p. 13.
