# Internal and renal potassium flows

At time `t` and state `x`:
`kPl = mPl / vPl`, `kInt = mInt / vInt`, `kIC = mIC / vIC`,
`kECF = (mPl + mInt) / (vPl + vInt)`, `cAl = 85 * nAl`,
`nAls = max 0 ((kECF / 144) / 0.00972 - 2)`, `rhoAl = (66.4 + 0.273 * cAl) / 89.6050`,
`gammaAl = aDt * cAl ^ bDt`, `lambdaAl = aCdS * cAl ^ bCdS` (`Real.rpow`),
`mGutSS = 0.9 * phiInSS / kGut`, `gammaIn = max 1 (aIn * (mGut - mGutSS) + 1)`,
`omega = max 0 (m * (kIC - kICBase) + 1)` with `m = 0` in the baseline, `m = -0.1` for
collecting-duct reabsorption and `m = 0.1` otherwise,
`phiECF = pECF * (kPl - kInt)`, `phiECtoIC = rhoAl * insulin t * mmRate vMax kM kInt`,
`phiICtoEC = pTrans * (kIC - kInt)`, `phiFil = phiGFR * kPl`, `phiProx = 0.92 * phiFil`,
`phiMd = phiFil - phiProx`, `phiDt = phiDtEq * gammaAl * gammaIn` (times `omega` for distal
secretion), `phiDtK = phiMd + phiDt`, `phiCd = phiCdEq * lambdaAl` (times `omega` for
collecting-duct secretion), `phiCdR = aCd * phiDtK` (times `omega` for collecting-duct
reabsorption) and `phiUK = phiDtK + phiCd - phiCdR`. These are defined for every state; for a
negative `cAl` the powers take `Real.rpow`'s values, and `mmRate vMax kM kInt` divides by
`kM + kInt`, which is `0` when that sum is `0`.
