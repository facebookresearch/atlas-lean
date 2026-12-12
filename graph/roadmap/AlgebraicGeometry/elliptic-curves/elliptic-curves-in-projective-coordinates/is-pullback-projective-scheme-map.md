# The projective Weierstrass scheme commutes with base change

Let `W` be a Weierstrass
curve over a commutative ring `R` and `S` a commutative `R`-algebra (in the same universe), with
`W_S = W.baseChange S`. Then the square
```
Proj S_{W_S} ──→ Proj S_W
     │                 │
  Spec S   ──────→  Spec R
```
formed by `projectiveSchemeMap`, the two structure morphisms and `Spec (R → S)` is a pullback
square of schemes. It is checked on the cover of `Proj S_W` by the charts `D₊(Y)` and `D₊(Z)`,
where it reduces to `S ⊗[R] B_W ≅ B_{W_S}` and `S ⊗[R] A_W ≅ A_{W_S}`.

## Sources

- Stacks Project, Tag 01N2 (Lemma 27.11.6), <https://stacks.math.columbia.edu/tag/01N2> (`Proj` commutes with base change `R → R'` for `B = R' ⊗_R A`, checked over the standard opens `D₊(f)`) motivates the argument. This theorem does not identify `S ⊗[R] S_W` with `S_{W_S}` as graded rings: it proves the square of schemes from the pushouts on the charts `D₊(Y)` and `D₊(Z)` (`isPushout_awayY`, `isPushout_awayZ`); EGA II, Proposition 2.8.10, as cited by that tag.
