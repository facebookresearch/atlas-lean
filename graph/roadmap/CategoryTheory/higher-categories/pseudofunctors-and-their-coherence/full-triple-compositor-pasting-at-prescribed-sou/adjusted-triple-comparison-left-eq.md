# Adjusted Triple Comparison Left eq

If `hm : f ≫ g = m` and `ht : m ≫ h = t`, then
`P.mapComp' m h t ht ≪≫ whiskerRightIso (P.mapComp' f g m hm) (P.map h)`
equals `P.tripleComparisonLeft f g h t ((congrArg (fun k => k ≫ h) hm).trans ht)`.
