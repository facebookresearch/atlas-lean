# Phi List hps link

With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`phiList (hps (link h1 h2)) = phiList (hps h1) + phiList (hps h2) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1)`.
(Derived here from the link-potential identity `phiHp_link`.)
