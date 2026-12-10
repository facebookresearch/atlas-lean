
# Labor market with firm dynamics and privately known productivity

Time is continuous. A unit measure of identical, risk-neutral, infinitely lived workers discount at rate $r > 0$; each is employed at some wage, unemployed with home production $b \ge 0$, or an entrepreneur trying to start a firm. A firm has productivity $x \in [0, 1]$, known only to itself, and constant returns: with $n$ employees its flow revenue is $n\,p(x, \theta)$, where $p$ is increasing in both arguments with $p(0, \theta) > b$, and the aggregate state $\theta \in [\underline\theta, \bar\theta]$ changes at Poisson rate $\alpha \ge 0$ according to transition probabilities $H(\theta' \mid \theta)$.

- *Hiring.* Hiring at rate $H = nh$ costs $n\,p(x, \theta)\,c(h)$, with $c$ continuously differentiable and strictly convex, $c(0) = c'(0) = 0$.
- *Turnover of firms.* New firms start at rate $\mu > 0$ with one employee and productivity drawn uniformly on $[0, 1]$; firms die at rate $\delta(\theta) \ge 0$; at rate $\gamma \ge 0$ a firm's productivity is redrawn from $\Gamma_1(\cdot \mid x)$, which is stochastically increasing in $x$ with $\Gamma_1(0 \mid 0) = 1$.
- *Job offers.* Offers are allocated at random across all workers, employed or not. Firms post wages, cannot commit to future wages and do not match outside offers; a worker takes the outside offer with the higher expected value, breaking ties toward the outside offer, with no recall. Each of the $E_t < U_t$ entrepreneurs among the $U_t$ nonemployed succeeds at rate $\mu/E_t$.
- *Distribution.* $G(x)$ is the measure of nonemployed workers plus workers employed at firms with productivity below $x$; $(\theta, G)$ is the aggregate state.

## Depends on

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- M. G. Coles and D. T. Mortensen, "Equilibrium labor turnover, firm growth, and unemployment", *Econometrica* 84(1):347–363, 2016, <https://doi.org/10.3982/ECTA10700>: Section 2 (the model) and Section 3.1 (the reduction of $G$ to $G(x)$ under firm-size independence).
