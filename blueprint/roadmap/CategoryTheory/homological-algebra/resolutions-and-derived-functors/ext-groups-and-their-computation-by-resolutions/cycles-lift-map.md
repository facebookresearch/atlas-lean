# Cycles Lift Map

Let `C` be abelian with hom-set universe `v`, let `X : C`, and let `I` be a supplied
injective resolution of `Y`. For `n : ℕ`, factor the incoming differential through the
native kernel defining the degree-`n` cocycles. On a preceding-term morphism
`t : X → I^(prev n)`, this map is the cocycle `t ≫ d_I(prev n,n)`; the cocycle
condition is the zero composite of two successive differentials. This construction
uses the given resolution and does not require category-wide injective resolutions
or a choice of Ext universe.
