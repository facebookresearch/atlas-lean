# de Oliveira–Denti–Mihm–Ozbek rationally inattentive preferences

Preferences over menus of acts reveal a hidden information cost: under their axioms, a menu is valued by the best net value of acquiring information before choosing, with a canonical cost, unique for a fixed utility scale, recovered from menu rankings.

**Setting.** $\Omega$ is finite and acts map $\Omega$ to lotteries over a prize set. The prior $\mu\in\Delta(\Omega)$ is part of the representation, determined from preferences over singleton menus. Menus $F$ are nonempty finite sets of acts, ranked by $\succsim$. An information structure is identified with a Bayes-plausible distribution $\pi$ over posteriors $\gamma\in\Delta(\Omega)$.

**Theorem (de Oliveira, Denti, Mihm and Ozbek 2017).** $\succsim$ satisfies their axioms (weak order, continuity, unboundedness, preference for flexibility, aversion to contingent planning, independence of degenerate decisions and dominance) if and only if there are an unbounded affine utility $u$ and a proper lower semicontinuous information cost $c$ giving the following representation. The canonical cost can be chosen convex, monotone in the Blackwell order and normalized to zero at the uninformative structure, and $\succsim$ is represented by

$$
V(F)=\max_{\pi}\Bigl[\int\max_{f\in F}\sum_{\omega}\gamma(\omega)\,u(f(\omega))\,d\pi(\gamma)-c(\pi)\Bigr].
$$

The utility is unique up to positive affine transformation, and for a fixed utility scale the canonical cost is unique (doubling both $u$ and $c$ doubles $V$ and represents the same preference); posterior-separable costs are special cases.

## Depends on

- [Posterior-separable information cost](posterior-separable-cost.md)

## Proof depends on

None.

## Expansion

- Independence for singletons gives affine utility and expected utility over acts.
- Aversion to contingent planning makes $V$ convex in a suitable dual sense; dominance pins the prior.
- Convex duality between the menu value function and information structures yields the canonical cost as a Fenchel-type conjugate, unique by construction.

## Sources

- [Rationally inattentive preferences and hidden information costs](https://doi.org/10.3982/te2302) — de Oliveira, H., Denti, T., Mihm, M. and Ozbek, K. (2017), Theoretical Economics 12, 621–654.
