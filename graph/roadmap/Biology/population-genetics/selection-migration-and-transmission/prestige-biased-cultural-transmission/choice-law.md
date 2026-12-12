# Measure of prestige-biased role-model choices

For a success-bias weight `α`, a
success-bias function `β`, trait values `A` of $m + 1$ role-models and an estimation error `e`,
the measure on the choices `s : Fin n → Fin (m + 1)` of `n` copiers built one choice at a time:
given the choices `xs` of the first `i` copiers, copier $i + 1$ chooses role-model `j` with weight
`max (choiceProb α β A e xs j) 0`.

## Sources

- introduced here, for the role-model choice process of S. Egozi and Y. Ram, *Prestige bias in cultural evolutionary dynamics*, R. Soc. Open Sci. 11 (2024) 230650, equations (2.7)–(2.10), which is stated there for the success-bias function `β` of equation (2.5), for weights $\alpha_{i,j}$, which may depend on the copier and the role-model, and for estimation errors $e_i$, which may depend on the copier.
