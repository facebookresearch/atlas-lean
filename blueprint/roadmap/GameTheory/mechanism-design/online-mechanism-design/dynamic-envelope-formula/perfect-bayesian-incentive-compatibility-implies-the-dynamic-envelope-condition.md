# Perfect Bayesian incentive compatibility implies the dynamic envelope condition

In a regular dynamic environment, every perfect Bayesian incentive-compatible choice rule satisfies the dynamic envelope condition ICFOC. In particular each agent's period-0 interim expected payoff is determined by the allocation rule up to a constant. The proof, here and in the source (footnote 22), does not use the utility-spreadability condition U-SPR.

## Proof sketch

The envelope theorem for arbitrary choice sets does not apply directly: a change in the current type changes the distribution of future types, and hence of future reports and allocations under a fixed reporting plan, so the payoff of a given strategy can be nondifferentiable or even discontinuous in the type. The proof therefore works with a state representation. Consider the direct mechanism in which each agent reports his initial type in period $0$ and his shocks afterwards, as in the lemma on the payoff from misreporting the initial type. Because the choice rule is PBIC, truthful reporting at all truthful histories is an equilibrium of that mechanism; in particular agent $i$ cannot gain by misreporting his initial type and then reporting the shocks truthfully, so his equilibrium payoff is

$$V_i(\theta_{i0}) = \sup_{\hat\theta_{i0} \in \Theta_{i0}} W_i(\hat\theta_{i0}, \theta_{i0}) = W_i(\theta_{i0}, \theta_{i0}).$$

By the lemma the functions $W_i(\hat\theta_{i0}, \cdot)$ are Lipschitz with a common constant $M$, so

$$
|V_i(\theta'_{i0}) - V_i(\theta_{i0})| \le \sup_{\hat\theta_{i0}} |W_i(\hat\theta_{i0}, \theta'_{i0}) - W_i(\hat\theta_{i0}, \theta_{i0})| \le M|\theta'_{i0} - \theta_{i0}|
$$

, and $V_i$ is Lipschitz on the open interval $\Theta_{i0}$, hence, by Rademacher's theorem, differentiable within $\Theta_{i0}$ at almost every point of it; since $\Theta_{i0}$ is open, the difference quotients at such a point are taken over a whole neighborhood, so $V_i$ is differentiable there in the ordinary sense. At such a point the report $\hat\theta_{i0} = \theta_{i0}$ is optimal and $W_i(\theta_{i0}, \cdot)$ is differentiable, so the envelope inequalities, applied on a compact subinterval containing the point in its interior after an affine change of variable, give $V_i'(\theta_{i0})$ $= \partial W_i(\theta_{i0}, \theta_{i0}) / \partial \theta_{i0}$, which the lemma computes. Conditioning each term of that formula on agent $i$'s realized types and allocations up to period $t$ (the law of iterated expectations), the expected derivative $\partial Z_{i,(0),t}/\partial\theta_{i0}$ becomes the impulse response $I_{i,(0),t}$, which is ICFOC$_{i,0}$. ICFOC$_{i,s}$ for $s > 0$ follows by the same argument, since agent $i$'s problem at a truthful period-$s$ history is the period-$0$ problem indexed by that history. For the last claim, $V_i$ is Lipschitz with constant $M$, so for $\theta'_{i0} < \theta_{i0}$ in $\Theta_{i0}$ the function $V_i / M$ (extended arbitrarily outside $\Theta_{i0}$; if $M = 0$, $V_i$ is constant) is $1$-Lipschitz on $[\theta'_{i0}, \theta_{i0}]$, hence absolutely continuous there, and the fundamental theorem of calculus for absolutely continuous functions gives $V_i(\theta_{i0}) - V_i(\theta'_{i0})$ $= \int_{\theta'_{i0}}^{\theta_{i0}} V_i'$. By ICFOC$_{i,0}$, $V_i'$ is almost everywhere the expected sum on the right of the envelope condition, which at period $0$ involves only the type process, the utilities and the allocation rule $\chi$; so $V_i$ is determined by $\chi$ up to the constant $V_i(\theta'_{i0})$.

## Depends on

- [Perfect Bayesian incentive compatibility and the dynamic envelope condition](perfect-bayesian-incentive-compatibility-and-the-dynamic-envelope-condition.md)

## Proof depends on

- [The payoff from misreporting the initial type is equi-Lipschitz and differentiable in the true type](the-payoff-from-misreporting-the-initial-type-is-equi-lipschitz-and-differentiable-in-the-true-type.md)
- [Lipschitz functions are differentiable almost everywhere](../../../../Analysis/real-functions/differential-calculus/lipschitz-functions-are-differentiable-almost-everywhere.md)
- [Envelope inequalities at an optimal choice](../../../../Analysis/real-functions/differential-calculus/envelope-theorems-for-arbitrary-choice-sets/envelope-inequalities-at-an-optimal-choice.md)
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)
- [A $1$-Lipschitz function on $[a,b]$ is absolutely continuous with essentially bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/absolutely-continuous-on-interval-and-e.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Alessandro Pavan, Ilya Segal and Juuso Toikka, "Dynamic Mechanism Design: A Myersonian Approach", Econometrica 82(2) (2014), 601–653, doi:10.3982/ECTA10269, Section 3.1, Theorem 1, footnotes 22–24 and the discussion following it (p. 614–615); proof in the Appendix, with footnote 40.
