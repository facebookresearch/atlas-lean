# Based Hom Pullback Equiv

For arbitrary `i : W₀ ⟶ W` and `p : W₀ ⟶ pullback f g`, maps `h : W ⟶ pullback f g`
with `i ≫ h = p` correspond bijectively to pairs `a : W ⟶ X`, `b : W ⟶ Y` satisfying
`a ≫ f = b ≫ g`, `i ≫ a = p ≫ pullback.fst f g`, and `i ≫ b = p ≫ pullback.snd f g`.
Only this pullback is required, and `i` may be nonmonic.
