# Top State interior

Given `TopState r lam v U`, `v < ub`, `0 < D`, and `D ≤ buyerPotC r v q` for all `q < ub`,
`diminishCurve r D ub` satisfies `TopState (diminishCurve r D ub) (Real.exp (-D) * lam - (1 -
Real.exp (-D))) v ub`.
