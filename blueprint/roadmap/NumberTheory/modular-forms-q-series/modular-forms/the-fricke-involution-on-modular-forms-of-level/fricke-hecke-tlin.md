# The Fricke involution commutes with `T_p` away from the level, in weight two

For
`N ≥ 1`, a prime `p` not dividing `N` and every cusp form `f` of weight `2` for `Γ₀(N)` (all of
`S₂(Γ₀(N))`, not only its new subspace), `(T_p f) ∣[2] W_N = T_p (f ∣[2] W_N)`, where
`f ↦ f ∣[2] W_N` is the Fricke operator `CuspForm.fricke N 2`, with
`W_N = ModularForm.frickeGL N = !![0, -1; N, 0]`, and `T_p` is `CuspForm.heckeTLin 2`,
`f ↦ ∑_{j=0}^{p-1} f ∣[2] !![1, j; 0, p] + f ∣[2] !![p, 0; 0, 1]`.

## Sources

- J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., CUP, 1997, online edition, §2.4, pp. 18–19, for the statement on all of `S₂(Γ₀(N))`: there the `T_p`, `p ∤ N`, and the `W_q`, `q ∣ N`, "together generate a commutative ℚ-algebra", and `W_N` is the product of the `W_q`; H. Darmon, *Rational points on modular elliptic curves*, CBMS 101, AMS, 2004, author's version, (2.12), p. 17, and p. 18, for the statement on the new subspace `S₂^new(N)`; W. A. Stein, *Modular Forms: A Computational Approach*, AMS, 2007, author's version, §10.5, p. 183, for the operator `W_N`.
