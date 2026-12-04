# Aggregator environments with strict single crossing

There are finitely many agents $1, \dots, I$; agent $i$ has a payoff type $\theta_i$ in a compact set $\Theta_i \subseteq \mathbb{R}$, and $\Theta = \Theta_1 \times \dots \times \Theta_I$. Outcomes are lotteries $Y = \Delta(X)$ over a compact set $X$ of deterministic outcomes, and agent $i$ has a von Neumann–Morgenstern utility $u_i : Y \times \Theta \to \mathbb{R}$, which may depend on the other agents' types. A *social choice function* is a map $f : \Theta \to Y$.

The environment has *monotone aggregators* if for each $i$ there are a continuous function $h_i : \Theta \to \mathbb{R}$, strictly increasing in $\theta_i$, and a function $v_i : Y \times \mathbb{R} \to \mathbb{R}$, continuous in its second argument, with $u_i(y, \theta) = v_i(y, h_i(\theta))$. The utility $v_i$ satisfies *strict single crossing* if for all $\phi < \phi' < \phi''$ and $y, y' \in Y$,

$$
v_i(y, \phi) > v_i(y', \phi) \ \text{and} \ v_i(y, \phi') = v_i(y', \phi') \implies v_i(y, \phi'') < v_i(y', \phi'').
$$

The aggregators are *linear* if $h_i(\theta) = \theta_i + \sum_{j \neq i} \gamma_{ij}\theta_j$ with $\gamma_{ij} \in \mathbb{R}$; the *interdependence matrix* $\Gamma$ has entries $|\gamma_{ij}|$ off the diagonal and $0$ on it.

## Depends on

None.

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 2 (pp. 1178–1180) and Section 6 (p. 1191).
