# Sustainable plans are characterized by the no-expropriation constraint

In the [political game](payoffs-and-equilibrium-in-the-political-game.md) under Assumptions 1–3, let $(M, x)$ be a social plan with
$M_t \in \mathcal M_t$ and $x_t \ge 0$, and let $\alpha$ be a profile of citizens' reporting strategies. Write $K_t$ and $L_t$ for the capital and aggregate
labour that $(M, x, \alpha)$ generates when every politician offers $M_t$, keeps it and consumes $x_t$. Suppose that

1. each citizen's reporting strategy in $\alpha$ maximizes his expected utility given the allocations of $M$, with consumption $\tilde c_t$ at every
   date; and
2. for every $t$, $\sum_{s \ge 0} \delta^s v(x_{t+s}) \ge v(F(K_t, L_t))$.

Then $M$ is sustainable with rents $x$, supported by an equilibrium in which the citizens follow $\alpha$ on the equilibrium path and the
null strategy (the message $z^\emptyset$) off it, the citizens replace the politician exactly at the public histories off the path, and every
politician off the path expropriates all output and pays no consumption. In particular the initial politician is never replaced along the
equilibrium path. Conversely, every sustainable mechanism with rents $x$, supported with reporting profile $\alpha$ on the path, satisfies 1
and 2.

## Proof

*Converse.* Condition 1 holds because the citizens' strategies are best responses on the path, where every politician keeps $M_t$ (a single
citizen's report does not move the public history); condition 2 is item 1 of
[the no-expropriation constraint](../dynamic-mirrlees-taxation-under-political-economy/sustainability-reduces-to-the-no-expropriation-constraint.md).

*Politician on the path.* Since $v' > 0$, $v$ is increasing by the [mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md), and $v(0) = 0$, so $v \ge 0$. A politician
who follows the plan from date $t$ on is never replaced and gets $\sum_{s \ge 0} \delta^s v(x_{t+s})$. Deviating at stage 4 of date $t$ gives at most
$v(F(K_t, L_t))$ at date $t$ and nothing later, because he is replaced. Offering a different submechanism $\tilde M_t \ne M_t$ at stage 1 leads the citizens to send $z^\emptyset$ within date $t$, so labour is $0$, output is $F(K_t, 0) = 0$, and he is replaced, getting $0$. Choosing a different rent $\tilde x_t$ at stage 4 gives $v(\tilde x_t) \le v(F(K_t, L_t))$ at date $t$ and nothing afterwards, because he is replaced.
By condition 2 and $v \ge 0$, no deviation pays.

*Politicians off the path.* Once the public history is off the path, the citizens send $z^\emptyset$ at every later report, so output is $0$ at
every later date; there every action gives the politician $v(0) = 0$. At stage 4 of the date of a deviation, the deviating politician will be
replaced whatever he does, so expropriating all output, worth $v(F(K_t, L_t))$, is a best response because $v$ is increasing.

*Citizens.* On the path a single citizen's report changes only his own allocation, so by condition 1 following $\alpha$ is a best response. Off
the path every politician pays no consumption, so supplying labour cannot raise utility, which is non-increasing in labour; sending $z^\emptyset$
is a best response. Off the path every politician behaves the same way, so the elector is indifferent and replacement is a best
response. On the path, replacing the politician moves the public history off the path, after which each citizen gets $u(0, 0 \mid \theta)$ at
every date; keeping him gives the continuation of the plan, at least what sending $z^\emptyset$ from then on gives, which is at least that stream, since
consumption is non-negative and $u$ is non-decreasing in consumption.
So keeping the politician is a best response.

*No replacement.* If $M$ is sustainable with rents $x$ and reporting profile $\alpha$ on the path, the converse gives conditions 1 and 2, and the
first part then gives an equilibrium sustaining $M$ with rents $x$ in which the initial politician is never replaced along the equilibrium path.

*Beliefs.* The politician's payoff depends only on aggregates, which strategies determine, and each citizen knows his own type history, so
beliefs derived by Bayes' rule on the path and any beliefs off the path complete the equilibrium.

## Depends on

- [Payoffs and equilibrium in the political game](payoffs-and-equilibrium-in-the-political-game.md)
- [Sustainable mechanisms with a self-interested politician](../dynamic-mirrlees-taxation-under-political-economy/sustainable-mechanisms-with-a-self-interested-politician.md)

## Proof depends on

- [Sustainability and the no-expropriation constraint](../dynamic-mirrlees-taxation-under-political-economy/sustainability-reduces-to-the-no-expropriation-constraint.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Daron Acemoglu, Mikhail Golosov and Aleh Tsyvinski, "Dynamic Mirrlees Taxation under Political Economy Constraints", *The Review of Economic Studies* 77(3) (volume dated 2010; first published online December 2009), 841–881, <https://doi.org/10.1111/j.1467-937X.2009.00587.x>, Section 3.1, Lemma 1 (the necessity of (8), the sufficiency of (8) under replacement after any deviation, and the absence
  of replacement along the equilibrium path) with its proof. The page states the no-replacement clause in the form: every sustainable
  mechanism is sustained, with the same rents, by an equilibrium without replacement along the equilibrium path.
