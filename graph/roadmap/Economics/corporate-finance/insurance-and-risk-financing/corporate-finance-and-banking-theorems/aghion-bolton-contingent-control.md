# Aghion-Bolton contingent control allocation

With incomplete contracts and conflicting objectives, allocating control to the entrepreneur in good states and to the investor in bad states, as debt does on default, can achieve efficiency that any fixed allocation misses.

**Setting.** An entrepreneur without wealth needs $K>0$ from an investor. A state $\theta\in\{\theta_g,\theta_b\}$ is realized and a verifiable signal $s\in\{g,b\}$ reveals it; then the controlling party chooses an action $a$ from a finite set. The action yields verifiable return $y(a,\theta)\ge 0$ and a nonverifiable private benefit $l(a,\theta)\ge 0$ to the entrepreneur; neither $a$ nor $\theta$ is contractible except through $s$. The investor maximizes his share of $y$; the entrepreneur maximizes her share of $y$ plus $l$. The first-best action $a^{FB}(\theta)$ maximizes $y+l$. Suppose in $\theta_g$ the entrepreneur's preferred action is first best, in $\theta_b$ the investor's preferred action is first best, and there is a feasible state- and verifiable-output-contingent repayment schedule that leaves the first-best action optimal for each assigned controlling party and yields the investor expected repayment at least $K$. Aggregate first-best cash flow alone does not imply this pledgeability condition.

**Theorem (Aghion and Bolton 1992).**

1. The contingent allocation giving control to the entrepreneur when $s=g$ and to the investor when $s=b$, together with a suitable repayment from $y$, implements the first best and satisfies the investor's participation constraint.
2. Suppose moreover that $\theta_g$ has positive probability, that entrepreneur control in both states violates the investor's participation constraint, and that investor control in $\theta_g$ leads to an action with strictly smaller surplus $y+l$ than $a^{FB}(\theta_g)$. Then no fixed allocation of control implements the first best; contingent control, which resembles debt with control passing to the creditor on default, is strictly better.

## Expansion

- Verify that each controlling party chooses the first-best action in its assigned state, so total surplus is maximal.
- Use the repayment schedule assumed in the setting, which is feasible, keeps the first-best action optimal for each controlling party and gives the investor at least $K$. The inequality $E[y(a^{FB})]\ge K$ alone is not enough.
- Check that each unilateral allocation either violates participation or distorts the action in some state.

## Depends on

None.

## Proof depends on

None.

## Sources

- [P. Aghion, P. Bolton, An Incomplete Contracts Approach to Financial Contracting, Review of Economic Studies 59 (1992) 473–494](https://doi.org/10.2307/2297860)
