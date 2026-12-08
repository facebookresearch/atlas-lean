# Prime sums of a Galois character, from the Chebotarev density theorem

Let `N ≥ 1` and let
`χ : Gal(ℚ̄/ℚ) → ℂˣ` be a nontrivial character with open kernel, with value `c(p)` at the arithmetic
Frobenius elements at every prime `p ∤ N` (for `χ` unramified at `p`, see `exists_frobValue`).
Assuming the Chebotarev density theorem (`ChebotarevDensity`), for every `δ > 0`,

$$\Bigl|\sum_{p \nmid N} c(p)\, p^{-x}\Bigr| \le \delta \sum_p p^{-x}$$

for all real `x > 1` close enough to `1`.

The bound is a consequence of Chebotarev density, not of a bound on Dirichlet `L`-functions: for
each value `u` of `χ`, the primes `p ∤ N` with `c(p) = u` have Dirichlet density `1/n`, where `n` is
the order of the image of `χ`, so `∑_{p ∤ N} c(p) p^{-x} / ∑_p p^{-x}` tends to
`(1/n) ∑_u u = 0`. The proof is worked out here. This little-o estimate replaces the corresponding
input of Deligne–Serre's §8.7, where the twisted prime sums are bounded.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §8.7, pp. 526–527.
