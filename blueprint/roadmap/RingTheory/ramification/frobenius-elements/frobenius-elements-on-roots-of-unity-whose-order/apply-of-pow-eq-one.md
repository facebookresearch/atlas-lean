# A Frobenius element raises roots of unity whose order is a unit of the valuation subring to the `q`-th power

**A Frobenius element raises roots of unity whose order is a unit of the valuation subring to
the `q`-th power.** Let `K` and `L` be fields with `[Algebra K L]`, let `A` be a valuation subring
of `L`, let `q : ℕ`, and let `σ : L ≃ₐ[K] L` be a Frobenius at `q` for `A` (`A.IsFrobeniusAt σ q`:
`σ` lies in the decomposition subgroup of `A` and acts on the residue field of `A` by
`x ↦ x ^ q`). Let `n : ℕ` be such that `(n : L) ∉ A.nonunits`, that is, `n` is a unit of `A`, and
let `ζ : L` satisfy `ζ ^ n = 1`. Then `σ ζ = ζ ^ q`.

## Sources

- J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 8.18, p. 143, for the Frobenius element at a prime `p ∤ n` of `ℚ(ζ_n)`; the proof here compares `σ ζ` with `ζ ^ q` modulo the maximal ideal of `A`.
