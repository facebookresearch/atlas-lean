# Optimal mechanisms are randomizations over favored-agent mechanisms

In [allocation with costly verification](allocation-with-costly-verification-and-no-transfers.md), a mechanism is optimal if and only if it is equivalent to a randomization over optimal [favored-agent mechanisms](favored-agent-mechanisms.md).

## Proof sketch

Because a lie is caught exactly when the liar is checked, incentive compatibility says that every type's probability of getting the good is at least the payoff of any claim, so with $\varphi_i$ the minimum over types of $i$'s probability of getting the good, the constraint binds as $\bar q_i = \bar p_i - \varphi_i$ for the reduced forms, and the objective becomes $\mathbb E \sum_i \big( p_i(t)(t_i - c_i) + \varphi_i c_i \big)$. For fixed $\varphi$, every solution of the relaxed problem is a threshold mechanism: types with $t_i - c_i$ below the threshold get the good with probability exactly $\varphi_i$, and above it the highest net value wins. Optimizing over the feasible $\varphi$, whose extreme points give each agent's default probability to a single agent, yields randomizations over favored-agent mechanisms.

## Depends on

- [Allocation with costly verification and no transfers](allocation-with-costly-verification-and-no-transfers.md)
- [Favored-agent mechanisms](favored-agent-mechanisms.md)

## Proof depends on

None.

## Sources

- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification", American Economic Review 104(12) (2014), 3779–3813, doi:10.1257/aer.104.12.3779, Section II, Theorem 1 (p. 3784); proof sketch in Section V (pp. 3793–3797) and proof in the Appendix (pp. 3806–3812).
- Elchanan Ben-Porath, Eddie Dekel and Barton L. Lipman, "Optimal Allocation with Costly Verification: Online Appendix" (May 2014), Parts 1, 2 and 4, the reduction and the omitted steps of the proof of Theorem 1.
