# A colimit-preserving opposite Yoneda embedding

For an infinity-category D, choose an auxiliary ambient universe V in which D and its mapping spaces are small. The opposite covariant Yoneda functor i:D→Fun(D,Spc_V)^op is fully faithful. Its target admits U-small colimits, and a U-small cone in D is a colimit exactly when its image under i is. The original colimit universe U is retained; the auxiliary target is not claimed presentable.

## Proof sketch

Write i(d)=Map_D(d,−) as an object of the opposite functor category. Yoneda gives full faithfulness. Pointwise U-small limits of Spc_V-valued functors give U-small colimits in the opposite category. A cone is a colimit there iff Map_D(d,−) is the pointwise limit of the represented diagram, which is exactly the mapping-space definition of that cone being a colimit in D. Hence i preserves and reflects every U-small colimit that exists in D, without requiring D to admit V-colimits.

## Depends on

- [Space-valued presheaves on a small infinity-category](../../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.3.5.7 and its complete two-line opposite-Yoneda proof, p401; explicit auxiliary-universe dictionary.
