# Near-optimality of preprocessing

Let `0 < ε < 1` and `u* = R⁻¹(ε)`, and let finitely many
functions `Dᵢ` be monotone with values in `[0, 1]`, with objective integrand `G = 1 - ∏ Dᵢ`.
Assume, for allowances `aᵢ` and nonnegative `bᵢ`:

* `1 - Dᵢ` is integrable on `(2, ∞)` and on `(u*, ∞)`;
* the tail bounds `∫₂^∞ (1 - Dᵢ) ≤ aᵢ` and `∫_{u*}^∞ (1 - Dᵢ) ≤ bᵢ`;
* the potential bounds `∑ ln(1 + aᵢ) ≤ R(2)` and `∑ ln(1 + bᵢ) ≤ ε`.

The tail bound at `2` implies `aᵢ ≥ 0` for each index in the finite family.

Then dilating by `1 + ε` and cutting at `u*` lowers the objective by at most `5ε`:
`∫₁^∞ G(x) dx - ∫_{(1, u*]} G((1 + ε) x) dx ≤ 5ε`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §5.2, Near-optimality, and Appendix E.2, Lemmas 14 and 15. In a feasible input of (P1), `Dᵢ` is buyer `i`'s virtual-value CDF and `Fᵢ` its value CDF. Set `cᵢ(p) = p (1 - Fᵢ(p)) / Fᵢ(p)`. Lemma 30 supplies `aᵢ = cᵢ(2)` and `bᵢ = cᵢ(u*)`, with `u* = R⁻¹(ε)`; the two log bounds are (C2) at `2` and `u*`. Here the functions and allowances need only satisfy the stated hypotheses. The paper bounds `∫₀^∞ G` via a revenue bound rather than the tail bound at `2`.
