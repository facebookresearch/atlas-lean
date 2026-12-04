
# Cross-margin complementarity characterizes assortative matching

In the [assignment economy with large firms](assignment-economy-with-large-firms.md), consider the *cross-margin complementarity* condition on $[0, \infty)^4$,

$$F_{12} F_{34} \ge F_{23} F_{14}.$$

1. (sufficiency) If $F_{12} F_{34} > F_{23} F_{14}$ everywhere on $[0, \infty)^4$, then for all type measures $H_w$ and $H_f$, every equilibrium has positive assortative matching.
2. (necessity) If for all type measures $H_w$ and $H_f$ some equilibrium has positive assortative matching, then $F_{12} F_{34} \ge F_{23} F_{14}$ everywhere on $[0, \infty)^4$.
3. The same holds for negative assortative matching with the inequalities reversed.

## Depends on

- [Assignment economy with large firms](assignment-economy-with-large-firms.md)

## Proof depends on

- [Equilibrium allocations maximize total output](equilibrium-allocations-maximize-total-output.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs the following (proof obligations):

- [the welfare page](equilibrium-allocations-maximize-total-output.md) is applied, after checking its hypotheses on profits, full use of resources and market clearing for the equilibria considered (proof obligation);

- the local step of the source's sufficiency proof. For a match $(x, y, \theta)$ and a firm type $y'$, let $\tilde\theta = \tilde\theta(x, y')$ be defined by $f_3(x, y', \tilde\theta) = f_3(x, y, \theta)$, and let the marginal benefit of moving resources of type $y'$ onto workers of type $x$ be

    $$\Lambda(y'; x, y, \theta) = f(x, y', \tilde\theta) - \tilde\theta\, f_3(x, y', \tilde\theta).$$

    The obligation is that $\partial \Lambda / \partial y' = f_2(x, y', \tilde\theta)$, and that along a level set the comparison has a sign. For fixed $y'$ and a level $L$, let the intensity $\varphi(x) > 0$ be defined by $f(x, y', \varphi) - \varphi f_3(x, y', \varphi) = L$. Then, at $(x, y', \varphi(x), 1)$,

    $$\frac{d}{dx}\, f_2\bigl(x, y', \varphi(x)\bigr) = \frac{F_{12} F_{34} - F_{23} F_{14}}{-\varphi(x)\, F_{33}},$$

    a positive multiple of $F_{12} F_{34} - F_{23} F_{14}$;

- the global step: if the type allocation has points $(x_1, y_1)$ and $(x_2, y_2)$ with $x_1 > x_2$ and $y_1 < y_2$, then a feasible reallocation strictly raises total output. This covers type measures with mass points and, by the source's approximation argument, with densities;

- necessity: if the condition fails at a point, then by continuity it fails strictly on a neighborhood, and there are type measures concentrated there for which no equilibrium is positively assortative;

- the existence of the equilibria the statement quantifies over is not claimed here; the statement concerns those that exist.

## Sources
- J. Eeckhout and P. Kircher, "Assortative matching with large firms", *Econometrica* 86(1):85–132, 2018, <https://doi.org/10.3982/ECTA14450> (version read: the authors' accepted manuscript in the University of Edinburgh repository; its numbering may differ from the journal article): Section 3.1, Proposition 1 with condition (13) and its proof sketch, and the remaining proof in the Appendix (Parts I and II, with (18)–(23)). The source states the condition on $\mathbb R_+^4 = [0, \infty)^4$.
