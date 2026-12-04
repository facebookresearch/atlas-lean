# Positive integer powers have a deep principal-unit image

Let $A$ be a characteristic-zero discrete valuation ring complete for its maximal-ideal-adic topology, and put $U_j=\{u\in A^\times:u-1\in\mathfrak m^j\}$. For every integer $m\ge1$, there are $s,t\ge1$ such that the image of $U_s$ under $u\mapsto u^m$ is exactly $U_t$.

## Proof sketch

List the prime factors $\ell_i$ of $m$ with multiplicity. Characteristic zero makes each $\ell_i$ nonzero in $A$. Choose a uniformizer $\pi$ and write $\ell_i=c_i\pi^{e_i}$ with $c_i$ a unit, so $\ell_iA=\mathfrak m^{e_i}$. Put $E=\sum_i e_i$ and $s=1+E$. At every successive level $s+\sum_{j<i}e_j$, one has $e_i<(\ell_i-1)(s+\sum_{j<i}e_j)$. The existing deep prime-power theorem therefore maps that principal-unit group onto the next level. Composing the power maps gives exponent $\prod_i\ell_i=m$ and final level $t=s+E$. For $m=1$, the list is empty and the identity map works at level1.

## Depends on

- [Principal units of a local ring](../../../../local-rings/units-residues-dimension-and-depth-of-local-ring/principal-units.md)

## Proof depends on

- [`U_n ^ p = U_{n + e}` for `e < (p - 1) n`](../../../../valuation-rings/henselian-rings-and-hensel-s-lemma/map-pow-principal-units-eq.md)
- [A nonzero DVR element is a unit times a uniformizer power](dvr-element-uniformizer-factorization.md)
- [A DVR uniformizer generates the maximal ideal](dvr-uniformizer-generates-maximal-ideal.md)
- [The prime-factor list multiplies to a positive integer](positive-integer-prime-factor-product.md)
- [Every member of a natural prime-factor list is prime](prime-factor-list-members-are-prime.md)

## Sources

- ATLAS existing native principal-unit power proofs — [checked source](https://github.com/facebookresearch/atlas-lean/blob/9d17044a283736277972f0aca369fd5b69f487de/MathlibExt/RingTheory/DiscreteValuationRing/PrincipalUnitsPow.lean#L219), IsDiscreteValuationRing.map_pow_principalUnits_eq, with its Hensel proof at lines126–214; only the ideal-indexed integer theorem is used.
- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factors.lean#L55), Nat.prod_primeFactorsList and Nat.prime_of_mem_primeFactorsList; exact declaration, hypotheses and proof read.
