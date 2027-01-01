# Terminal susceptible level in the box

Under `Params.Valid`, for every admissible input
and every trajectory with `(S(0), E(0), I(0)) ∈ 𝕏_M`, if `S(t) → S_∞` then
`S_∞ ≤ γ_nom / β_nom`.

## Remarks

In general, if $\alpha$ is a preordered topological space with closed lower rays, $x$ is a proper filter on $\beta$, $f \colon \beta \to \alpha$ tends to $a$ along $x$, and $f(c) \le b$ eventually along $x$, then $a \le b$.

## Sources

- Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.2, Lemma 1, assertion 2 (the bound on `lim x₁`).
- Mathlib, [`le_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean#L133 "le_of_tendsto"), for the remark.
