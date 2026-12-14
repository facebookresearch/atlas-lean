# State interior

Given `BuyerState r lam v u`, `v < ub ≤ u`, `0 < D`, and `D ≤ buyerPotC r v q` for all `q <
ub`, `diminishCurve r D ub` satisfies `BuyerState (diminishCurve r D ub) (Real.exp (-D) * lam -
(1 - Real.exp (-D))) v ub`.
