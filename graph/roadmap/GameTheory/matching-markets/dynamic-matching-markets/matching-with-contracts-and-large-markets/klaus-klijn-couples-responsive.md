# Stable matchings with weakly responsive couples

In a finite labor market with single workers, couples and unit-capacity hospitals, a stable matching exists whenever each couple's preferences are weakly responsive.

**Setting.** There are finitely many doctors, and the set $H$ of hospitals is finite. Each hospital has one position and a strict preference over individual doctors and remaining vacant. Single doctors have strict preferences over $H\cup\{u\}$, $u$ meaning unemployment. A couple $c=(m,w)$ has a strict preference $\succ_c$ over pairs in $(H\cup\{u\})^2$ other than $(h,h)$ with $h\in H$. A matching is stable if it is individually rational (for couples including against either member leaving), no single doctor and hospital block, and no couple and one or two hospitals block. A couple $c=(m,w)$ blocks a matching $\mu$ with the pair $(h,h')$ if $(h,h')\succ_c\mu(c)$, the hospital $h$ (unless $h=u$) has $m$ already or prefers $m$ to the doctor or vacancy it has, and the same holds for $h'$ and $w$. So a hospital that has one spouse compares the other spouse with this one, even if both move.

**Definition (Weak responsiveness).** There are strict individual rankings $\succ_m,\succ_w$ on $H\cup\{u\}$. A one-job pair $(h,u)$ beats $(u,u)$ exactly when $h\succ_m u$, and likewise for $(u,h)$ and $w$. Holding the other spouse's weakly acceptable assignment fixed, an improvement in a spouse's individual ranking to a weakly acceptable assignment strictly improves the couple's ranking, whenever the compared pairs are feasible. A feasible pair of jobs that are both individually worse than unemployment is worse for the couple than $(u,u)$.

**Theorem (Klaus and Klijn 2005).** If every couple's preference is weakly responsive, the set of stable matchings is nonempty.

**Remark.** The rule for blocking matters. Suppose that a hospital that would lose one spouse compared the other one only with a vacancy. Take one hospital $h$, which ranks $w$ first, then a single doctor $s$ who wants the position, then $m$, and a couple with $(h,u)\succ_c(u,h)\succ_c(u,u)$. The position would pass from $w$ to $m$, from $m$ to $s$ and from $s$ to $w$, and no matching would be stable.

## Expansion

- Use the individual preferences to define an associated market of singles and run deferred acceptance there.
- In a pair with which a couple blocks, a job that is unacceptable to the spouse concerned can be replaced by unemployment; if both jobs are unacceptable, the last part of the definition excludes the block.
- Let $\mu$ be stable for the singles and let $c$ have the jobs $(a,b)$. If $c$ blocks with $(h,h')$, stability gives $a\succeq_mh$ and $b\succeq_wh'$. Weak responsiveness, used for one spouse at a time, then gives $(a,b)\succeq_c(h,h')$, a contradiction, unless $(h,h')=(b,a)$, where neither step is feasible.
- If $(b,a)\succ_c(a,b)$ and both hospitals prefer it too, let the couple exchange its jobs. The hospitals only gain and nobody else moves, so no single doctor and no other couple gets a new way to block, and this couple has none left either. Each couple exchanges at most once, and the final matching is stable.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Klaus and Klijn, Stable matchings and preferences of couples, Journal of Economic Theory 121 (2005), 75-106](https://doi.org/10.1016/j.jet.2004.04.006)
- [Klaus, Klijn and Nakamura, Corrigendum: Stable Matchings and Preferences of Couples, UFAE and IAE Working Papers 708.07 (2007)](https://ideas.repec.org/p/aub/autbar/708.07.html): adds the condition on two unacceptable jobs to the definition of 2005
