# Fishburn skew-symmetric bilinear utility

Fishburn's skew-symmetric bilinear utility drops transitivity and independence yet keeps a numerical representation of pairwise comparisons, and every convex compact set of lotteries still has a best element.

**Setting.** Let $\mathcal{P}$ be the convex set of probability measures with finite support on a set of outcomes, and $\succ$ an asymmetric relation on $\mathcal{P}$ with $p \succsim q$ meaning not $q \succ p$. Fishburn's axioms are: continuity (if $p \succ q \succ r$ then $q \sim \alpha p + (1-\alpha) r$ for some $\alpha \in (0,1)$), dominance (convexity of upper and lower sections under mixtures) and symmetry (a mixing symmetry condition on indifferences).

**Theorem (Fishburn 1982).** The relation $\succ$ satisfies Fishburn's continuity, dominance and symmetry axioms if and only if there is $\phi \colon \mathcal{P} \times \mathcal{P} \to \mathbb{R}$, linear in each argument separately with respect to mixtures and skew-symmetric, $\phi(q,p) = -\phi(p,q)$, such that

$$
p \succ q \iff \phi(p,q) > 0.
$$

The function $\phi$ is unique up to multiplication by a positive constant. Moreover, every nonempty compact convex set of lotteries supported on a common finite set of outcomes contains an element $p^*$ with $\phi(p^*, q) \ge 0$ for every $q$ in the set.

**Remarks.** Expected utility is the case $\phi(p,q) = \mathbb{E}_p u - \mathbb{E}_q u$. Regret theory is a special case.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Fix two lotteries and use continuity and dominance on the segment and triangle they span to construct $\phi$ locally.
- The symmetry axiom makes the local constructions consistent, giving a bilinear skew-symmetric $\phi$ on all of $\mathcal{P}$.
- For the maximal element, view $\phi$ restricted to a finite simplex as the payoff of a symmetric zero-sum game; the minimax theorem yields an optimal mixed strategy $p^*$ with $\phi(p^*, q) \ge 0$ for all $q$.

## Sources

- [Fishburn, P. C. (1982). Nontransitive measurable utility. Journal of Mathematical Psychology 26, 31-67.](https://doi.org/10.1016/0022-2496(82)90034-7)
