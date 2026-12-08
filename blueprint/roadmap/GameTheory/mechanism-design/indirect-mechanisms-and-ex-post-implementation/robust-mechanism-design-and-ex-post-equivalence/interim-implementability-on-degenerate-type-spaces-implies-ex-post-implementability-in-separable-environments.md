# Interim implementability on degenerate type spaces implies ex post implementability in separable environments

In a [separable environment](separable-environments.md), suppose that for every agent $i$ and every $\theta_{-i} \in \Theta_{-i}$, $F$ is [interim implementable](interim-and-ex-post-implementability.md) on the finite common prior type space in which agent $i$'s types are $\Theta_i$ and every other agent $j$ has a single type with payoff type $\theta_j$, with the uniform prior over agent $i$'s types; or on some payoff type space in which every payoff type of agent $i$ assigns probability $1$ to $\theta_{-i}$. Then $F$ is ex post implementable. In particular, this holds if $F$ is interim implementable on every finite common prior [type space](type-spaces-with-known-payoff-types.md), or on every payoff type space.

## Proof sketch

On either type space, interim incentive compatibility for agent $i$ says that a map $g^{i,\theta_{-i}} : \Theta_i \to Y$ selecting from $F(\cdot, \theta_{-i})$ makes truth-telling optimal for $i$ when the others' payoff types are known to be $\theta_{-i}$. By separability the common component of $g^{i,\theta_{-i}}(\theta_i)$ is $f_0(\theta_i, \theta_{-i})$ and agent $i$ cares only about it and his own component, so

$$
f(\theta) = \big(f_0(\theta), g_1^{1,\theta_{-1}}(\theta_1), \dots, g_I^{I,\theta_{-I}}(\theta_I)\big)
$$

selects from $F$ and is ex post incentive compatible.

## Depends on

- [Separable environments](separable-environments.md)
- [Type spaces with known payoff types](type-spaces-with-known-payoff-types.md)
- [Interim and ex post implementability](interim-and-ex-post-implementability.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Proposition 2 (p. 1794) is printed as: "In separable environments, if $F$ is interim implementable on every common prior payoff type space $\mathcal{T}$, then $F$ is ex post implementable." The statement on this page instead states the degenerate-type-space form proved in the proof of Proposition 2 (pp. 1794–1795) and its discussion (p. 1796).

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 4.1, Proposition 2 and its proof (pp. 1794–1795), with the discussion following Corollary 1 (p. 1796).
