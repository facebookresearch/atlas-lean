# Agent parameters of the presymptomatic-spread epidemic mean-field game

The infection
rate `λ^{SA}` (`rateSA`) and the baseline infection rate `η` (`baselineRate`), the rates `λ^{AI}`
(`rateAI`) and `λ^{AR}` (`rateAR`) from the infectious state without symptoms to the symptomatic
and the recovered state, the recovery and death rates `λ^{IR}` and `λ^{ID}` (`rateIR`, `rateID`)
of a symptomatic agent, the health cost `c^h` (`healthCost`, used at `a` and `i`), the discount
`γ` (`discount`) and the terminal cost `φ` (`terminalCost`, used at `r` and `d`). The rates are
nonnegative and `γ > 0`. An attribute of the agents, such as age, is modelled by one structure per
attribute.

## Sources

- S. Y. Olmez, S. Aggarwal, J. W. Kim, E. Miehling, T. Başar, M. West and P. G. Mehta, "Modeling Presymptomatic Spread in Epidemics via Mean-Field Games", arXiv:2111.10422v1, Section II.A and Fig. 1 (the transition graph without `η` and `λ^{AR}`, the costs, the discount and the terminal cost; the rates on `{a, i, r, d}` depend on the attribute); S. Y. Olmez et al., "How does a Rational Agent Act in an Epidemic?", arXiv:2206.02222v1, Section II.A and Fig. 1 (the baseline rate `η` and the transition `a → r`). Not stated in the cited sources, whose Fig. 1(b) fixes `c^h(a) = 0` and `c^h(i) = 1`: the general health costs `c^h(a)`, `c^h(i)`.
