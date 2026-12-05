# Roots of unity congruent to one modulo `ℓ ^ m`, `ℓ ^ m ≥ 3`, are trivial

Let `ℓ` be a
prime and `A` a ring in which `ℓ` is a left non-zero-divisor and every element divisible by all
powers of `ℓ` is zero, and let `m` satisfy `ℓ ^ m ≥ 3`. If `a ∈ A` satisfies `a ^ n = 1` for some
`n ≠ 0` and `ℓ ^ m ∣ a - 1`, then `a = 1`.

For `A = ℤ_[ℓ]` this is the statement that `1 + ℓ ^ m ℤ_ℓ` contains no nontrivial roots of unity,
used in the proof of Conrad, *Semistable reduction for abelian varieties*, Proposition 6.5,
pp. 23–24, for `ℓ ^ m = ℓ` odd and `ℓ ^ m = 4`; for `A = Matrix ι ι ℤ_[ℓ]` it says that an element
of finite order of `GLₙ(ℤ_ℓ)` congruent to `1` modulo `ℓ ^ m` is `1`. The bound is sharp:
`-1 ∈ ℤ_[2]` has order `2` and is congruent to `1` modulo `2`.

It complements the commutative results
`IsLocalRing.eq_one_of_pow_eq_one_of_sub_one_mem_maximalIdeal` (an order `n` that is a unit) and
`IsDiscreteValuationRing.eq_one_of_pow_eq_one_of_mem_principalUnits` (a level above the valuation
of `n`): here `A` need not be commutative and no condition is put on `n`; for `A = ℤ_[ℓ]` it also
covers `ℓ` odd and `m = 1`, which neither of them covers.
