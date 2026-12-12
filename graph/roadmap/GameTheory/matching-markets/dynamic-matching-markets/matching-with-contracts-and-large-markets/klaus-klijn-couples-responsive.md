# Stable matchings with weakly responsive couples

In a labor market with single workers, couples and unit-capacity hospitals, a stable matching exists whenever each couple's preferences are weakly responsive.

**Setting.** Hospitals $H$ each have one position and a strict preference over individual doctors and remaining vacant. Single doctors have strict preferences over $H\cup\{u\}$, $u$ meaning unemployment. A couple $c=(m,w)$ has a strict preference $\succ_c$ over pairs in $(H\cup\{u\})^2$ other than $(h,h)$ with $h\in H$. A matching is stable if it is individually rational (for couples including against either member leaving), no single doctor and hospital block, and no couple and one or two hospitals block.

**Definition (Weak responsiveness).** There are strict individual rankings $\succ_m,\succ_w$ on $H\cup\{u\}$. A one-job pair $(h,u)$ beats $(u,u)$ exactly when $h\succ_m u$, and likewise for $(u,h)$ and $w$. Holding the other spouse's weakly acceptable assignment fixed, an improvement in a spouse's individual ranking to a weakly acceptable assignment strictly improves the couple's ranking, whenever the compared pairs are feasible. A feasible pair of jobs that are both individually worse than unemployment is worse for the couple than $(u,u)$.

**Theorem (Klaus and Klijn 2005).** If every couple's preference is weakly responsive, the set of stable matchings is nonempty.

## Expansion

- Use the individual preferences to define an associated market of singles and run deferred acceptance there.
- Show that weak responsiveness transfers individual stability to the couple level, ruling out couple blocks.
- Handle acceptability boundaries separately, where responsiveness is not required.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Klaus and Klijn, Stable matchings and preferences of couples, Journal of Economic Theory 121 (2005), 75-106](https://doi.org/10.1016/j.jet.2004.04.006)
