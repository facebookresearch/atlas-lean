# Oesterlé's parameter `U`

For a natural number `h` let `m` be the least integer
`m ≥ 1` with `m² + m ≥ h/2` if `h ≠ 4`, and `m = 3/2` if `h = 4` (`oesterleM h`), let
`m' = ⌊m⌋`, and for a natural number `d` let `U = (√d / 2)^{1/m}` (`oesterleU d h`). Then
1. `m ≥ 1`;
2. `h < 2m'² + 2m' + 1`;
3. if `d > 4`, then `U > 1` and `U^{m'} ≤ √d / 2`;
4. every natural number `T` with `2^{T - 1} ≤ h` satisfies `T ≤ 2m`.

Item 2 is the inequality contradicted in part 1 of Oesterlé's Lemme 1, item 3 bounds the
products `p^ℓ p'^{ℓ'}` with `ℓ + ℓ' ≤ m'` there, and item 4 is used in part 3 with `T` the
number of prime divisors of `d` (recomputed: for `h = 4`, `T ≤ 3`; for `h ≠ 4` and `m = 1`,
`h ≤ 3` and `T ≤ 2`; for `m ≥ 2`, `2^{T-1} ≤ h ≤ 2m² + 2m < 2^{2m}`).

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, the choice of `U` and the proof of Lemme 1 (p. 318).
