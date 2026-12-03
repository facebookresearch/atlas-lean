# Pazuki's Proposition 5.5, with the constant of the unconditional bound, and its consequence

**Pazuki's Proposition 5.5, with the constant of the unconditional bound, and its
consequence**: let `r > 0` be even, `Y = Im τ`, and `e(a, b) = (1/r)(τa + b)` for
`a, b ∈ {0, …, r-1}^g` (`Siegel.torsionPoint`). Then

1. for every `τ ∈ 𝔖_g`, `max_{a, b} ‖θ‖²(τ, e(a, b)) ≥ (det Y)^{1/2}`;
2. for every `τ ∈ 𝔉_g` and `z ∈ ℂ^g`, `‖θ‖²(τ, z) ≤ c_D(g) (det Y)^{1/2}`, with the constant
   `c_D(g) = (2 / (1 - exp(-π c₀ √3/2)))^{2g}` (`Siegel.davidThetaConst`);
3. for every `τ ∈ 𝔉_g`, with `S = ∑_{a, b} ‖θ‖²(τ, e(a, b))`,
   `(g/4) log 2 ≤ ½ log(2^{g/2} S) - ¼ log det Y ≤ ½ log c_D(g) + (g/4) log 2 + g log r`.

Every point of `(1/r)(ℤ^g + τℤ^g)` has the theta norm of some `e(a, b)`
(`Siegel.exists_thetaNorm_eq_thetaNorm_torsionPoint`), so the maximum in item 1 is the maximum over
`Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, as in Pazuki's item (i). Pazuki's `S` is the sum over
`Z_r(τ)`; that the points `e(a, b)` represent each class of `Z_r(τ)` exactly once, which identifies
it with the `S` here, is not proved here. Pazuki states item 2, and the upper bound of item 3,
with the constant `c(g) = (2 + (2/3^{1/4}) 2^{g³/4})^g`, citing Graftieaux; here they carry the
constant `c_D(g)` of the proof of the unconditional bound.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, Proposition 5.5 and its proof, pp. 18–19; S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991), 121–160, Lemma 3.4, p. 128, and §6, Lemme 6.1, p. 157.
