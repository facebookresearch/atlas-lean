# Character sums on a Frobenius hyperplane with selected factors excluded

Let $q$ be a prime power, $n\ge 2$ an integer, $F=\mathbb F_q\subset E=\mathbb F_{q^n}$ and $\sigma(x)=x^q$.
For $f=\sum_i f_i X^i\in F[X]$ write $f(\sigma)x=\sum_i f_i x^{q^i}$. Set

$$
D=1+X+\cdots+X^{n-1},\qquad V=\{x\in E:D(\sigma)x=0\}.
$$

Let $T$ be any subset of the distinct monic irreducible factors of $D$ in $F[X]$. For $x\in V$ put

$$
w_T(x)=\prod_{P\in T}\frac{\mathbf 1_{(D/P)(\sigma)x\ne 0}}{1-q^{-\deg P}},
$$

where the indicator is $1$ when its condition holds and $0$ otherwise. Each quotient removes one copy of $P$; $w_\varnothing=1$ even at zero.

Then $V$ has dimension $n-1$ over $F$ and $\sum_{x\in V} w_T(x)=q^{n-1}$. For every nontrivial group homomorphism $\chi:E^\times\to\mathbb C^\times$, extended by $\chi(0)=0$, and every additive character $\psi:(V,+)\to\mathbb C^\times$ (including the trivial one),

$$
\left|\sum_{x\in V} w_T(x)\chi(x)\psi(x)\right|\le 2^{|T|}q^{n/2}.
$$

## Depends on

- [Finite fields](../../../finite-field-existence.md)
- [Polynomials in Frobenius and their action on a vector](frobenius-annihilator.md)
- [Unique factorization for polynomials over a field](../../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md)
- [Multiplicative characters extended by zero](../../../../../NumberTheory/exponential-sums/multiplicative-characters-extended-by-zero/the-multiplicative-character-structure-on-a-mono.md)
- [Additive characters and Gauss sums](../../../../../NumberTheory/exponential-sums/gauss-sums-of-characters/pairing-additive-and-multiplicative-characters-i.md)

## Proof depends on

- [Frobenius coordinates of the trace hyperplane](frobenius-coordinates-of-the-trace-hyperplane.md): $V\cong F[X]/(D)$ through $\sigma$, so $\dim_FV=n-1$, with jointly surjective residue maps $\pi_P$.
- [Excluded-factor weights as averages of additive characters](excluded-factor-weights-as-averages-of-additive-characters.md): $w_T$ as a signed combination of averages of additive characters of $V$, nontrivial except for $S=\varnothing$.
- [A Gauss sum bound on an additive subgroup](gauss-sum-bound-on-an-additive-subgroup.md): $|\sum_{x\in V}\chi(x)\psi(x)|\le|E|^{1/2}$ for nontrivial $\chi$ and any additive character $\psi$ of $V$.
- The sum of a nontrivial additive character over a finite abelian group is zero (Mathlib, `AddChar.sum_eq_ite`).
- The norm of a finite sum is at most the sum of the norms (Mathlib, `norm_sum_le`).
- Two finite sums can be exchanged (Mathlib, `Finset.sum_comm`).
- A finite set with $m$ elements has $2^m$ subsets (Mathlib, `Finset.card_powerset`).
- [Size of a finite vector space](../../../../../Algebra/zeros-of-polynomials/trinomial-root-counts-over-finite-fields/size-of-a-finite-vector-space.md): a vector space of dimension $n-1$ over $\mathbb F_q$ has $q^{n-1}$ elements.

## Expansion

- Formalize the statement, derived here.

## Related results

- [The squarefree-divisor bound for primitive $k$-normal elements](../../../structure-of-finite-fields/primitive-images-of-normal-elements/squarefree-divisor-bound.md) counts normal inputs to a polynomial in Frobenius, rather than summing on the hyperplane itself.

## Sources

Derived here. The conventions for characters and Gauss sums are those of the ATLAS pages linked above.
