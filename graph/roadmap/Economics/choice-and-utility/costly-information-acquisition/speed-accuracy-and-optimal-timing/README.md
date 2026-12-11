# Speed, accuracy and the optimal timing of choices

In the drift-diffusion model of choice, a decision maker watches a Brownian signal whose drift favors the better option and stops when its absolute value hits a boundary. Choice accuracy conditional on decision time rises, falls or stays constant exactly as the stopping boundary does. When the decision maker is uncertain about the utility difference and learns optimally at a flow cost, the optimal boundary collapses over time, which makes slower decisions less accurate.

## Idea

Conditional on stopping at time $t$ at the boundary, the posterior odds that the choice is correct are $\exp(\delta b(t)/\alpha^2)$, independent of the path before $t$; so accuracy inherits the monotonicity of the boundary. This turns the boundary into an observable object and links reaction-time data to a Bayesian optimal stopping problem.

## Statements

- [In a drift-diffusion model, accuracy moves with the boundary](ddm-accuracy-monotone-iff-boundary-monotone.md)

## Sources

- D. Fudenberg, P. Strack and T. Strzalecki, "Speed, accuracy, and the optimal timing of choices", *American Economic Review* 108(12) (2018), 3651–3684, <https://doi.org/10.1257/aer.20150742>.
