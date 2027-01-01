# Machina–Schmeidler probabilistic sophistication theorem

Savage's postulates without the sure-thing principle, with comparative probability strengthened to hold across all outcomes and backgrounds, still deliver a unique subjective probability through which acts are ranked by their induced distributions.

**Setting.** Let $S$ be an infinite state space with all subsets as events, $X$ an outcome set, and $\mathcal{F}$ the simple acts. Write $[x\text{ on }A;\,y\text{ on }B;\,g]$ for the act equal to $x$ on $A$, $y$ on $B$, and $g$ elsewhere. Assume Savage's P1 (weak order), P3 (eventwise monotonicity), P5 (nondegeneracy), P6 (small-event continuity), and the strong comparative probability axiom P4*: for disjoint $A,B$, outcomes $x^{*}\succ x$, $y^{*}\succ y$ and acts $g,h$,

$$
[x^{*}\text{ on }A;\,x\text{ on }B;\,g]\succsim[x\text{ on }A;\,x^{*}\text{ on }B;\,g]\implies[y^{*}\text{ on }A;\,y\text{ on }B;\,h]\succsim[y\text{ on }A;\,y^{*}\text{ on }B;\,h].
$$

**Theorem (Machina and Schmeidler 1992).** Under P1, P3, P4*, P5 and P6, the preference $\succsim$ is probabilistically sophisticated: there are a unique finitely additive, convex-ranged probability $\mu$ on $2^{S}$ and a mixture-continuous function $V$ on simple distributions, monotone in first-order stochastic dominance, with $f\succsim g\iff V(\mu\circ f^{-1})\ge V(\mu\circ g^{-1})$. The sure-thing principle P2 is not assumed.

## Expansion

- Show P4* implies Savage's P4 and defines a qualitative probability on events satisfying the fineness and tightness conditions.
- Use P6 to obtain a unique convex-ranged finitely additive $\mu$ representing that qualitative probability, without invoking P2.
- Show that acts inducing the same distribution under $\mu$ are indifferent, by swapping outcomes across equally likely disjoint events using P4*.
- Define $V$ on distributions and verify dominance monotonicity and mixture continuity.

## Depends on

- [Probabilistic sophistication](probabilistic-sophistication.md)

## Proof depends on

- [Probabilistic sophistication](probabilistic-sophistication.md)

## Sources

- [Machina and Schmeidler (1992), A More Robust Definition of Subjective Probability, Econometrica 60](https://doi.org/10.2307/2951565)
