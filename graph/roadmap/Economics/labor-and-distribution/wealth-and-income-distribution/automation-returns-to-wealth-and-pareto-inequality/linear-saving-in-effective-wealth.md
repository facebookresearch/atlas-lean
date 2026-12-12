
# Linear saving in effective wealth

In the [task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md), let $r > \rho$ and suppose $g = (r - \rho)/\sigma < r$. Then the plan

$$c_{z,t} = (r - g)\, x_{z,t}, \qquad \dot x_{z,t} = g\, x_{z,t}, \qquad x_{z,0} = w_z/r,$$

that is, $a_{z,t} = (w_z/r)(e^{g t} - 1)$, satisfies the budget constraint, the natural debt limit, the Euler equation $\dot c/c = (r - \rho)/\sigma$, and the transversality condition $e^{-\rho t} c_t^{-\sigma} x_t \to 0$.

## Depends on

- [Task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md)

## Proof depends on

The proof is a direct computation; it cites no outside theorem.

Since $\dot x = \dot a$ and $w_z + r a = r x$, the budget constraint reads $\dot x = r x - c$. With $c = (r - g) x$ this is $\dot x = g x$, so $x_t = (w_z/r) e^{g t} > 0$, which is the debt limit $a \ge -w_z/r$. Consumption is proportional to $x$, so $\dot c/c = g = (r - \rho)/\sigma$. Finally, $e^{-\rho t} c_t^{-\sigma} x_t$ is a constant times $e^{(-\rho - \sigma g + g) t} = e^{-(r - g) t}$, which tends to $0$ because $g < r$.

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.1, Lemma 1 and the policy functions (3). The source states that these policies solve the household problem; this page states the conditions they satisfy, and their optimality is a planned statement of this card.
