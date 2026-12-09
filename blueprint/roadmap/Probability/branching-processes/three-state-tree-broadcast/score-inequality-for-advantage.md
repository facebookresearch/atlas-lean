# A score inequality for three-state reconstruction advantage

Let $P_i$ be the observation law at root spin $i\in\{0,1,2\}$, each a probability mass function on the same space. Give the spins equal prior mass and let $m=(P_0+P_1+P_2)/3$. Let $A$ denote the expected total variation between the root posterior and its prior, with the uniform posterior assigned to observations of zero mass.

For a real score $f$ of the observation, assume $f$ is integrable under $P_0$ and $f^2$ is integrable under $m$. Then

$$
\bigl(\mathbb E_{P_0}f-\mathbb E_m f\bigr)^2
\le 12 A\,\mathbb E_m[f^2].
$$

## Depends on

- [Marginal](marginal.md)
- [Expected TV](expected-tv.md)

## Proof depends on

- [Posterior mul marginal](posterior-mul-marginal.md)

## Proof outline

Let $p_0(y)$ be the posterior mass of spin $0$ and put $s(y)=3p_0(y)-1$. The marginal expectation of $sf$ is the difference of means on the left. Apply Cauchy–Schwarz and use $\mathbb E_m[s^2]\le 12 A$.

## Sources

- [OpenAI, `mean` and `HasMean` for probability mass functions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Expectations.lean#L12-L25).
- [The posterior score, its second-moment bound, and `advantage_lower_from_score`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/ThreeState/Supercritical.lean#L235-L291).
