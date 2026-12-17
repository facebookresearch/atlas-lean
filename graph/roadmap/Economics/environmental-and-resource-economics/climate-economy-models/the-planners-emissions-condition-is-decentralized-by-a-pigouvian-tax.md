# The planner's emissions condition is decentralized by a Pigouvian tax

Work in the [cumulative-emissions climate–economy model](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md): $f : \mathbb R \to \mathbb R$ is the production function and $\gamma$, $\varphi$, $\phi$, $n$, $g$, $\eta$ and the time $t$ are real numbers ($\gamma$ the damage coefficient, $\varphi$ and $\phi$ the abatement-cost coefficients, $n$ and $g$ the growth rates of population and of labour productivity, $\eta$ the elasticity parameter). Output per effective worker is $\hat q(\hat k, E, T) = f(\hat k)\exp(-\gamma T^2/2 + \varphi E - \phi E^2/2)$, effective labour is $\hat L = e^{(n+g)t}$ and aggregate output is $Q = \hat L\,\hat q(\hat k, E, T)$. For an emissions tax $\tau$, the firm's condition for emissions is $\partial Q/\partial E = \tau$, where $\partial Q/\partial E$ is the derivative of $Q$ in $E$ with $\hat k$ and $T$ held fixed.

**Theorem.**

At any time, let $\hat c > 0$, $E$, $\hat k$, $T$ and $\lambda_S$ be given, and set the tax $\tau = \lambda_S\, e^{(n+g)t}\, \hat c^{\eta}$. Then the firm's condition $\partial Q/\partial E = \tau$ holds if and only if $\lambda_S = \hat c^{-\eta}\hat q\,(\varphi - \phi E)$, which is the planner's condition from part 1 of the model page.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Appendix A, printed pp. 124–125.
