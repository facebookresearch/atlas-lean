# Private-values type spaces and common priors

There are $n \ge 2$ bidders, assumed here, $N = \{1, \dots, n\}$. Bidder $i$ has a set $V_i$ of valuations (willingness to pay), a complete separable metric space (in particular $V_i$ may be finite), and a set $\Theta_i$ of types, a complete separable metric space; each type $\theta_i$ has a *preference type* $\hat v_i(\theta_i) \in V_i$, its willingness to pay for the object, and a *belief type* $\hat b_i(\theta_i) \in \Delta(\Theta_{-i})$, a Borel probability measure on $\Theta_{-i} = \prod_{j \neq i} \Theta_j$, where $\Delta(\cdot)$ carries the topology of weak convergence and the maps $\hat v_i$ and $\hat b_i$ are Borel measurable, assumed here. Distinct types of a bidder differ in their preference type or in their belief type. The product $\Theta = \prod_{i \in N} \Theta_i$ is a *private-values type space*; a profile $\theta \in \Theta$ is a state of the world.

A Borel probability measure $p_i$ on $\Theta$ is a *prior for bidder $i$* if, for every bounded measurable $\varphi : \Theta \to \mathbb{R}$,

$$
\int_{\Theta_i} \Big( \int_{\Theta_{-i}} \varphi(\theta_i, \theta_{-i}) \, d\hat b_i(\theta_i)(\theta_{-i}) \Big) \, dp_i|_{\Theta_i}(\theta_i) = \int_{\Theta} \varphi \, dp_i,
$$

where $p_i|_{\Theta_i}$ is the marginal of $p_i$ on $\Theta_i$; so the belief types are the posteriors of $p_i$. A *common prior*, or *prior*, is a prior for every bidder. The priors on $\Theta$ form a convex set: a convex combination of priors for bidder $i$ is again a prior for bidder $i$. Priors on several type spaces are compared on a common type space containing them all, whose type sets are the unions of theirs, as in the source's example (2).

## Depends on

None.

## Proof depends on

None.

## Sources

- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x, Sections 2.1–2.2 (pp. 215–216).
