# Majoritarian elections sustain the same plans

Modify the [political game](../sustaining-mechanisms-without-replacement/payoffs-and-equilibrium-in-the-political-game.md) so that the electoral decision is taken by majority vote: at date $t$ each citizen $i$ casts a vote
$\rho^i_t \in \{0, 1\}$ as a function of $\theta^{i,t}$, $z^{i,t-1}$, $h^{t-1}$ and $\upsilon_t$, the votes are measurable in $i$, and $\rho_t = 1$ (replacement) exactly when the set of citizens
voting $1$ has measure greater than $1/2$; only $\rho_t$ enters the public history. Let a plan be a sequence of feasible submechanisms $M_t$ and rents
$x_t \ge 0$ with reporting strategies $\alpha$ inducing aggregate labour $L_t$ and capital $K_t$, as in
[sustainable plans are characterized by the no-expropriation constraint](../sustaining-mechanisms-without-replacement/sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md). Then:

1. if, given $M$, $\alpha$ maximizes every citizen's expected utility (condition 1 there) and $\sum_{s \ge 0}\delta^s v(x_{t+s}) \ge v(F(K_t, L_t))$ for every $t$ (condition 2
   there), the plan is the equilibrium outcome of the majoritarian game in which every citizen votes to keep the politician on the equilibrium
   path and to replace him after any deviation;
2. conversely, in every equilibrium of the majoritarian game in which no politician is replaced along the equilibrium path, the rents satisfy
   $\sum_{s \ge 0}\delta^s v(x_{t+s}) \ge v(F(K_t, L_t))$ for every $t$.

## Proof

*Votes.* A single citizen's vote changes the measure of the set voting $1$ by zero, so it changes neither $\rho_t$ nor the public history nor any
player's payoff; every vote is a best response at every information set. The prescribed voting profile therefore yields $\rho_t = 0$ on the
equilibrium path and $\rho_t = 1$ at the date of any deviation.

*Other players in 1.* Given this replacement rule, the remaining steps of the proof of the characterization apply as written there, since they
use the electoral procedure only through the resulting $\rho_t$: by the [mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md) $v$ is increasing and $v \ge 0$; a politician
who follows the plan gets $\sum_{s \ge 0}\delta^s v(x_{t+s})$, while expropriating or choosing a different rent $\tilde x_t$ at stage 4 of date $t$ gives $v(\tilde x_t) \le v(F(K_t, L_t))$ at date $t$ and nothing afterwards, and offering a different
submechanism at stage 1 leads the citizens to send $z^\emptyset$ within date $t$, so output and his payoff are $0$; off the path output is $0$ and expropriating everything
at the date of a deviation is a best response; on the path condition 1 makes $\alpha$ a best response, and off the path, with no consumption paid,
$z^\emptyset$ is; beliefs by Bayes' rule on the path and arbitrary beliefs off it complete the equilibrium.

*2.* Along the path the politician in power at date $t$ is never replaced and receives $\sum_{s \ge 0}\delta^s v(x_{t+s})$. Deviating at stage 4 of date $t$ to
expropriate all output gives $v(F(K_t, L_t))$ at date $t$ and a nonnegative amount afterwards, since $v \ge 0$; as his equilibrium strategy is a best
response, the inequality follows.

## Depends on

- [Payoffs and equilibrium in the political game](../sustaining-mechanisms-without-replacement/payoffs-and-equilibrium-in-the-political-game.md)
- [Sustainable plans are characterized by the no-expropriation constraint](../sustaining-mechanisms-without-replacement/sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md)

## Proof depends on

- [Sustainable plans are characterized by the no-expropriation constraint](../sustaining-mechanisms-without-replacement/sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.1, Corollary 1 (the results of Lemma 1 remain valid with majoritarian elections) and its proof. The page states
  the majority rule for a continuum of voters as a measure condition, and states the corollary for the characterization of sustainable
  plans stated on [sustainable plans are characterized by the no-expropriation constraint](../sustaining-mechanisms-without-replacement/sustainable-plans-are-characterized-by-the-no-expropriation-constraint.md) (the weak no-replacement form of Lemma 1).
