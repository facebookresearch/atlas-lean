# Identified set and sharpness

The identified set collects every parameter value compatible with the distribution of observables under the maintained model; bounds are valid when they contain this set and sharp when they coincide with it, so sharp bounds exhaust the information in the data.

**Setting.** A model is a set $\mathcal S$ of admissible structures. Each $s\in\mathcal S$ induces a law $P_s$ of the observables $W$ and a parameter value $\theta(s)\in\Theta$. Let $P$ denote the observed law of $W$.

**Definition (Identified set).** The identified set at $P$ is

$$
\Theta_I(P)=\{\theta(s):\ s\in\mathcal S,\ P_s=P\}.
$$

The parameter is point identified at $P$ if $\Theta_I(P)$ is a singleton. If no admissible structure generates $P$, then $\Theta_I(P)=\emptyset$ and the model is refuted.

**Definition (Valid and sharp).** A set $B(P)\subseteq\Theta$ is valid if $\Theta_I(P)\subseteq B(P)$ and sharp if $B(P)=\Theta_I(P)$. For a real parameter, bounds $[L(P),U(P)]$ are sharp if $L(P)=\inf\Theta_I(P)$ and $U(P)=\sup\Theta_I(P)$; the interval equals the identified set only when the latter is an interval.

## Depends on

None.

## Proof depends on

None.

## Sources

- [C. F. Manski, Partial Identification of Probability Distributions, Springer Series in Statistics (2003)](https://doi.org/10.1007/b97478)
