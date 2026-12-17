# State top

Given `BuyerState r lam v u` and `0 < D < buyerPot r v`, `diminishCurve r D v` satisfies
`BuyerState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v`.
