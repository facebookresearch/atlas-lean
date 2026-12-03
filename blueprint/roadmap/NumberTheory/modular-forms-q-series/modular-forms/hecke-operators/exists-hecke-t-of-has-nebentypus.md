# The Hecke operator `T_p` on modular forms of type `(k, ε)`

Let `N ≥ 1`, let `ε` be a
Dirichlet character modulo `N`, let `f = ∑ aₙ qⁿ` be a modular form of weight `k` on `Γ₁(N)` of type
`(k, ε)` on `Γ₀(N)` (`ModularForm.HasNebentypus ε f`), and let `p` be a prime not dividing `N`.
Then there is a modular form `g` of weight `k` on `Γ₁(N)`, again of type `(k, ε)`, with

$$g = \sum_n a_{pn} q^n + \varepsilon(p)\, p^{k-1} \sum_n a_n q^{pn},$$

that is, `qCoeff g n = a_{pn} + ε(p) p^{k-1} a_{n/p}`, the last term only when `p ∣ n`.

Take `g = T_p f`, the double coset operator of `(1 0; 0 p)` for `Γ₁(N)` (`heckeTGamma1`); it has
type `(k, ε)` by `HasNebentypus.heckeTGamma1`. With the coset representatives `(1 j; 0 p)`,
`0 ≤ j < p`, and `σ (p 0; 0 1)` for `σ ∈ Γ₀(N)` with lower right entry `p` modulo `N`
(`CuspForm.sum_heckeCosetRepsGamma1`), and `f ∣[k] σ = ε(p) f`, one gets
`T_p f = U_p f + ε(p) f ∣[k] (p 0; 0 1)` (`coe_heckeTGamma1_of_hasNebentypus`), whose
`q`-expansion is computed by the uniqueness of `q`-expansions (`qCoeff_heckeTGamma1`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.6, p. 509, formula (1.6.1), which defines `f ∣ T_p` by this `q`-expansion and states without proof that it is a modular form of type `(k, ε)`; the proof here is worked out.
