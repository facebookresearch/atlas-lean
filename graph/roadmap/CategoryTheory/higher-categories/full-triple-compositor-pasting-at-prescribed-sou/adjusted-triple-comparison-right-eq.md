# Adjusted Triple Comparison Right eq

If `hm : g ≫ h = m` and `ht : f ≫ m = t`, then
`P.mapComp' f m t ht ≪≫ whiskerLeftIso (P.map f) (P.mapComp' g h m hm) ≪≫
(α_ (P.map f) (P.map g) (P.map h)).symm`
equals `P.tripleComparisonRight f g h t ((congrArg (fun k => f ≫ k) hm).trans ht)`.
