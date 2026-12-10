# An irreducible of degree $d$ over $\mathbb{F}_q$ divides $X^{q^n} - X$ exactly when $d$ divides $n$

Let $k$ be a finite [field](../../../Algebra/rings-and-fields/field.md) with $q$ elements, let $f \in k[X]$ be an irreducible polynomial of degree $d$, and let $n \ge 0$ be an integer ($n = 0$ is allowed). Then $f$ divides $X^{q^n} - X$ in $k[X]$ if and only if $d$ divides $n$.

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Lemma 5.4, p. 10; Theorem 3.3, p. 6, for $q = p$ prime.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Extension.lean#L178 "Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X"), in `Mathlib.FieldTheory.Finite.Extension`.
