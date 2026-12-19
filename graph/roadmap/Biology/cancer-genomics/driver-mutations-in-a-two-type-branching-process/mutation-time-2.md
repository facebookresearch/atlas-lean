# Mutation time driven by a parent population

For a rate `u`, a parent path `f` and a
clock value `γ`, `mutationTime u f γ = sInf {t | γ ≤ u ∫_{(-∞, t]} f}`. The Bochner integral is
`0` when `f` is not integrable on `(-∞, t]`, and `sInf` is `0` when the set is empty or not
bounded below.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1 (a type-`k` cell gives birth to a type-`(k + 1)` cell at rate `u_{k+1}`).
