# Boosting update

For functions `F f : X → ℝ` and a real number $\gamma$,

`boostUpdate F γ f x` is $F(x) + \gamma f(x)$.

## Sources

- introduced here, for the update $F_{t+1} = F_t + \gamma f_t$, Eq. (7), of R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481), Methods, Algorithm 1, step 4, which is stated there for a learning rate $0 < \gamma \le 1$ and the score $f_t$ of the selected variant.
