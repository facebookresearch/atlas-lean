# Available Rate

The available rate `χ` in equation (38) for rate cap `A` and cumulative supply `B`.
Equality uses the supply-limited branch. The application assumes the paper's regularity
for these functions; values of the derivative at finitely many corners do not affect doses.

This follows equation (38) of *Asymptotic analysis of optimal vaccination policies*, which
compares the cumulative rate cap `∫₀ᵗ A` with `B`. The maximal-effort rule of Theorem 2 of
M. J. Penn and C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of
Mathematical Biology 85 (2023), article 73, doi:10.1007/s11538-023-01179-8 (proved in
Appendix A, with existence in Lemma B.11), compares the cumulative effort `∫₀ᵗ χ` instead, and
the two can differ once supply binds and then loosens: for `A = 1 / 4` and `B t` equal to
`t / 8` on `[0, 2]`, `(2 t - 3) / 4` on `[2, 3]` and `3 / 4` afterwards, this rate gives
cumulative doses `1 / 2` from time `3` on, while the feasible schedule at rate `1 / 8` on
`[0, 2]` and `1 / 4` on `[2, 4]` delivers `3 / 4` by time `4`.
