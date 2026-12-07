# Complete-data likelihood of the generative mutual exclusivity model

For a pattern of
`n` genes, the joint probability that a patient has coverage indicator `c`, exclusively altered
gene `x`, true alteration statuses `t` and observed statuses `y`:
`P(C = c) · P(X = x) · ∏_g P(T g = t g | c, g = x) P(Y g = y g | T g = t g)`, where
`P(C = true) = γ`, `P(C = false) = 1 - γ` and `P(X = x) = 1 / n`. The hidden gene `X` is drawn
uniformly whether or not the patient is covered; it affects the alterations only when `c = true`.

## Sources

- E. Szczurek and N. Beerenwinkel, PLoS Comput. Biol. 10 (2014) e1003503, Materials and Methods, "Generative mutual exclusivity model", and Text S1, equation (1).
