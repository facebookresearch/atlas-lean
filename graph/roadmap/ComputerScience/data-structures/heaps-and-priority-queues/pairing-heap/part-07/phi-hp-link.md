# Phi Hp link

With `[LinearOrder α]`, for every `h1 h2 : Hp α`,
`phiHp (link h1 h2) = phiList (hps h1) + phiList (hps h2) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ) - 1) +
Real.logb 2 ((szHp h1 : ℝ) + (szHp h2 : ℝ))`.
(Identity (\*) in the proof of Lemma 23.3 in T. Nipkow (ed.),
*Functional Data Structures and Algorithms*, §23.2.)
