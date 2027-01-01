# The agent's payoff change from switching efforts

In a [screening model](screening-model.md), suppose $h\in\mathbb{R}^N$ and
$I:E\times\Theta\to\mathbb{R}$ witness
[multiplicative separability](multiplicative-separability.md) for its output
probabilities. Here $E$ is the effort space, $\Theta$ the type set, and $N$ the
number of outputs. For any type $\theta\in\Theta$, efforts $e,e'\in E$, and
fixed contract $w\in\mathbb{R}^N$, the change in the
[agent's payoff](agent-payoff.md) from $e'$ to $e$ is

$$
v^\theta_e(w)-v^\theta_{e'}(w)
=-(I(e,\theta)-I(e',\theta))\sum_{i=1}^N h_iw_i+c^\theta_{e'}-c^\theta_e,
$$

where $c^\theta_e$ is the effort cost.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Appendix A, equations (4)–(7). Read in the published version (open access, CC BY-NC 4.0).
