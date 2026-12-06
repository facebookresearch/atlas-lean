# Iterated integral over ordered times

For a list of reals and a time `t`,
`iteratedIntegral [] t = 1` and, for a list `a :: as`, the value at `t` is
`∫ u in a..max t a, iteratedIntegral as u`. For `[a_m, …, a_1]` this is
`∫_{a_m}^{t ∨ a_m} ∫_{a_{m-1}}^{u_1 ∨ a_{m-1}} ⋯ ∫_{a_1}^{u_{m-1} ∨ a_1} du_m ⋯ du_1`.

## Sources

- V. Brouard, "Genetic composition of supercritical branching populations under power law mutation rates", Ann. Appl. Probab. 35 (2025), 3717–3772; arXiv:2309.12055v3, Definition 2.3.
