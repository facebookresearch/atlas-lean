# Is Solution On

On a set `s` of real times, the GnRH equations for a nonempty network of `N` neurons.
Write `x, y` for the electrical traces, `ca` for calcium and `σ` for the shared signal.
At each time in `s`, derivatives within `s` satisfy, for every neuron `j`,

$$x_j'=τ(-y_j+4x_j-x_j^3-\mathrm{fall}(ca_j)),\qquad
 y_j'=τε k_j(x_j+a_1 y_j+a_2-η_j/(1+e^{-ρ_{syn}(σ-σ_{on})})).$$



$$ca_j'=τε(\mathrm{rise}(x_j)-(ca_j-ca_{bas})/τ_{Ca}),\qquad
 σ'=τ(δεσ-γ(σ-σ_0)\,\mathrm{reset}((\sum_i ca_i)/N-ca_{desyn})).$$

The reset level `σ₀`, onset threshold `σOn` and input steepness `ρSyn` are real. No initial
condition or smallness assumption is imposed. On the empty time set the condition is vacuous.

## Sources

- ATLAS roadmap, *Synchronization period in a GnRH neuron network model*, Model.
