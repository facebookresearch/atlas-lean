# Hecke eigenvalues make the coefficients multiplicative

Let `c : ℕ → R` satisfy
`c (p n) + b p · c (n / p) = a p · c n` for every prime `p ∤ N` and every `n`, where `c (n / p)` is
read as `0` when `p ∤ n` (`IsHeckeRec a b N c`), as the `q`-coefficients of an eigenvector of the
Hecke operators `T_p`, `p ∤ N`, do, with `b p = ε(p) p^{k-1}`. If `c n₀ ≠ 0` for some `n₀ ≠ 0`,
there is `m ≠ 0`, all of whose prime factors divide `N`, with `c m ≠ 0` and `c (m n) = c m · Λ(n)`
for every `n ≠ 0` prime to `N`, where `Λ = heckeMult a b` is multiplicative with
`Λ(p ^ r) = h_r` for every prime `p`, the sequence `h_0 = 1`, `h_1 = a p`,
`h_{r+2} = a p · h_{r+1} - b p · h_r` (`heckeSeq`, `heckeMult_prime_pow`).

This is the first step of the argument of the remark on Deligne–Serre's Proposition 5.1 that does
not pass through primitive forms; for `p ∤ N` the recurrence is (1.6.1) of Deligne–Serre.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, (1.6.1), p. 509, and Proposition 5.1, p. 518.
