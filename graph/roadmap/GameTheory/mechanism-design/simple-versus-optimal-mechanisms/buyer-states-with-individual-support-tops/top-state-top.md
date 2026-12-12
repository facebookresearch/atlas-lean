# Top State top

Given `TopState r lam v U` and `0 < D < buyerPot r v`, `diminishCurve r D v` satisfies
`TopState (diminishCurve r D v) (Real.exp (-D) * lam - (1 - Real.exp (-D))) v v`.
