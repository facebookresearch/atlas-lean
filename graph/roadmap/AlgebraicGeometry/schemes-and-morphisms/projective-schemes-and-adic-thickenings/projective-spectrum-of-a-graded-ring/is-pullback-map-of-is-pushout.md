# Local criterion for `Proj` and base change

Let `𝒜` grade the `R`-algebra `A`, `ℬ` grade
the `S`-algebra `B`, `R → S` a ring map and `φ : A → B` a graded ring map satisfying the irrelevant
ideal condition of `Proj.map`. Let `sᵢ ∈ 𝒜_{dᵢ}`, `dᵢ > 0`, be homogeneous elements whose basic
opens `D₊(sᵢ)` cover `Proj 𝒜`, and suppose that for every `i` the square of rings
`R → S`, `R → 𝒜₀ → A_(sᵢ)`, `A_(sᵢ) → B_(φ sᵢ)`, `S → ℬ₀ → B_(φ sᵢ)` is a pushout in
`CommRingCat`. Then
```
Proj ℬ ──Proj.map φ──→ Proj 𝒜
  │                       │
Spec S ──────────────→ Spec R
```
is a pullback square of schemes.

## Sources

- Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2>, whose proof is this local check over the standard opens. The source assumes `B = R' ⊗_R A`; here that hypothesis is replaced by the chartwise pushout condition (which it implies), required only on a covering family of charts.
