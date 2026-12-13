
# Log-supermodular payoffs give strictly assortative matching

In the [marriage model with search frictions](search-equilibrium-in-the-ntu-marriage-model.md), assume Assumption 1, that $f(x, y)$ is strictly increasing in $y$, and Assumption 2, the differential log-supermodularity condition

$$\frac{f_1(x, y_2)}{f(x, y_2)} > \frac{f_1(x, y_1)}{f(x, y_1)} \quad \text{for all } x \in [0, 1] \text{ and all } y_2 > y_1,$$

where $f_1$ is the partial derivative of $f$ in its first argument. Then in every search equilibrium matching is strictly positively assortative.

## Depends on

- [Search equilibrium in the marriage model with nontransferable utility](search-equilibrium-in-the-ntu-marriage-model.md)

## Proof depends on

- [A search equilibrium exists](a-search-equilibrium-exists.md): a proof prerequisite, for the almost-everywhere differentiability of equilibrium value functions.
- [Acceptance sets are upper intervals with an indifferent threshold partner](acceptance-sets-are-upper-intervals.md): a proof prerequisite.
- [Every type matches with a set of positive measure](every-type-matches-with-positive-measure.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- the set $\chi_1$ of types accepted by everyone is shown to be a nonempty interval $[\theta, 1]$ (the source's footnote 14) (proof obligation);
- on $\chi_1$ the value function is shown differentiable with derivative

    $$V'(x) = \int_{a(x)}^1 f_1(x, y) u(y)\, dy \,/\, (\kappa + \int_{a(x)}^1 u(y)\, dy),$$

    where the term from the moving threshold vanishes because $a(x)$ maximizes the values formula (the source's envelope step, equation (6)) (proof obligation);

- the integral inequality $\int_{a}^1 f_1 u > (f_1(x, a)/f(x, a)) \int_{a}^1 f u$ for a positive density $u$ under Assumption 2 (the source's equation (7)): write $f_1 = (f_1/f)\, f$ and use that $f_1(x, y)/f(x, y) > f_1(x, a)/f(x, a)$ for $y > a$ (proof obligation);
- the differentiability of the threshold partner $a(\cdot)$ used in the source's Step 3, which the source's Lemma 5 relates to that of $V$, is established, or Step 3 is rewritten with one-sided difference quotients (proof obligation);
- the source's Step 4, the recursion over the tiers $\chi_2, \chi_3, \dots$ of types accepted by the previous tier, is written out, including that the tiers exhaust $[0, 1]$, and the conclusion is checked against the definition of strictly positively assortative matching (proof obligation).

## Sources
- L. Smith, "The marriage model with search frictions", *Journal of Political Economy* 114(6):1124–1144, 2006, <https://doi.org/10.1086/510440> (version read: the author's copy with the journal pagination, <https://users.ssc.wisc.edu/~lones/wp-content/uploads/2016/12/marriage-JPE.pdf>): Assumption 2 with footnote 13, Proposition 3 and its proof (Steps 1–4, footnotes 14–16), and Lemma 5.
