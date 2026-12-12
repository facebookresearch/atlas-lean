# Battigalli: extensive-form rationalizability yields the backward induction outcome

Battigalli proved that in generic finite perfect-information games every profile surviving Pearce's extensive-form rationalizability reaches the backward induction outcome, and characterized extensive-form rationalizability by a best-rationalization principle.

**Setting.** Let $\Gamma$ be a finite extensive game with perfect information and no chance moves. It has no relevant ties if for every player $i$, every decision node of $i$, and distinct terminal nodes $z\ne z'$ following different actions at that node, $u_i(z)\ne u_i(z')$. Extensive-form rationalizability (Pearce) iteratively deletes, for each player, strategies that are not sequential best replies to some conditional probability system over the opponents' surviving strategies that, at every information set, assigns probability one to the opponents' surviving strategies whenever they are compatible with reaching that information set, and retains the highest earlier round of surviving strategies compatible with the information set otherwise. Let $z^{\mathrm{BI}}$ denote the backward induction outcome, unique under no relevant ties.

**Theorem (Battigalli 1997).** If $\Gamma$ has no relevant ties, every profile $s$ of extensive-form rationalizable strategies induces the backward induction outcome:

$$
z(s)=z^{\mathrm{BI}}.
$$

Moreover, extensive-form rationalizability coincides with the set of strategies justified by the best-rationalization principle, under which players at each information set attribute to opponents the highest degree of strategic sophistication consistent with that information set.

## Expansion

- Characterize extensive-form rationalizability through the best-rationalization principle by induction on the deletion rounds.
- Show by induction on the length of subgames, starting from the last movers, that at every round the strategies consistent with the highest degree of rationality prescribe backward induction play on the path they reach.
- No relevant ties ensure strict preferences at each step, so off-path deviations are never best replies to beliefs of maximal sophistication, and the realized path equals the backward induction path.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Battigalli, P. (1997). On rationalizability in extensive games. Journal of Economic Theory 74, 40-61](https://doi.org/10.1006/jeth.1996.2252)
