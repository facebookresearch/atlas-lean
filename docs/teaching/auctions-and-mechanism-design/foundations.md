# Foundations: rules, information and truthful payments

[Course home](README.md) · Next: [Single-parameter mechanisms](single-parameter.md)

Lessons 1–5 turn an auction rule into a game, separate what agents know when they act, reduce equilibrium analysis to truthful direct mechanisms, and construct the payments that make efficient choices truthful. Lesson 5 specializes everything to one item and adds a reserve price.

## Lesson 1. From a rule to a game

**Objectives.** Distinguish an *action*, a *report*, a *strategy*, an *outcome* and a *realized payment*. Build an indirect quasilinear mechanism, compute the payoffs it induces at every true type profile, and construct the direct rule that a strategy profile induces.

**Builds on.** The prerequisites only. Reading: AGT §§9.3.1–9.3.3 and 9.4.1–9.4.2.

**Model.** A finite set $I$ of agents; for each $i$, a type set $\Theta_i$ and an action set $X_i$; a set $A$ of feasible alternatives. An *indirect mechanism* is an outcome function
$$g : \textstyle\prod_i X_i \to A \times \mathbb{R}^I, \qquad g(x) = (a(x), p(x)),$$
where $p_i(x)$ is the payment agent $i$ makes to the seller. Agent $i$ of type $\theta_i$ values the alternative $a$ at $v_i(\theta_i, a)$ and has utility $u_i(\theta_i, (a,p)) = v_i(\theta_i,a) - p_i$. A *strategy* is a map $s_i : \Theta_i \to X_i$. At the true type profile $\theta$, the profile $s$ produces the outcome $g(s(\theta))$, where $s(\theta) = (s_j(\theta_j))_j$. A *direct* mechanism has $X_i = \Theta_i$: actions are reports.

The single-parameter case has its own record in the library, [`QuasilinearMechanism`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L90): an allocation rule and a payment rule on bid vectors in $\mathbb{R}^\iota$, with the allocation required to lie in a feasible set $X$ at every **nonnegative** bid profile; the utility of bidder $i$ with value $v$ is $v\,x_i(b) - p_i(b)$. Its direct form on nonnegative types is [`QuasilinearMechanism.toDirect`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L123).

**Three solution concepts.** Fix utilities and an outcome function.

- $s$ is a *dominant-strategy profile* ([`IsDominantStrategyProfile`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-profile.md)) if for every $i$, $\theta_i$, every action profile $x$ of the others and every $a\in X_i$, playing $s_i(\theta_i)$ is at least as good as $a$. The quantifier ranges over **all** action profiles $x$, not only those in the image of the others' strategies.
- $s$ is an *ex-post Nash equilibrium* ([`IsExPostNash`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/ExPostNash.lean#L40)) if at every type profile $\theta$, the action profile $s(\theta)$ is a pure Nash equilibrium of the complete-information game with payoffs $u_i(\theta_i, g(\cdot))$.
- A pure Nash equilibrium at a single type profile is the special case of one $\theta$.

**Proposition 1.1** (dominant strategies give a Nash equilibrium at every type profile). *If $s$ is a dominant-strategy profile, then for every $\theta$ the profile $s(\theta)$ is a pure Nash equilibrium.*

**In Lean.** In the library: [`isPureNash_of_isDominantStrategyProfile`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L110) (the proposition).

*Proof idea.* Dominance holds against every action profile, in particular against $x = s(\theta)$. Updating coordinate $i$ of $s(\theta)$ to $s_i(\theta_i)$ returns $s(\theta)$ itself, so the dominance inequality at $x=s(\theta)$ is exactly the Nash inequality for agent $i$. In the library this is [`isPureNash_of_isDominantStrategyProfile`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-pure-nash-of-is-dominant-strategy-pro.md), stated with costs $-u_i$.

**The strategy-induced direct rule.** Given $g$ and $s$, define $f(\theta) = g(s(\theta))$. Two facts need proofs, not definitions:

1. *Feasibility.* If every outcome of $g$ has a feasible alternative, so does every outcome of $f$, because $f$ only evaluates $g$.
2. *Outcome and payment equality.* At every type profile $\theta$, $f(\theta)$ and $g(s(\theta))$ agree in **both** coordinates: the alternative and the whole payment vector.

For quasilinear single-parameter mechanisms the library constructs $f$ as [`QuasilinearMechanism.ofStrategies`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L131) and proves equality on nonnegative types in [`QuasilinearMechanism.toDirect_ofStrategies`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L140). Read the definition: a negative bid is first rounded to $0$ before the strategies are applied, so the equality is stated for nonnegative type profiles only. No uniqueness of equilibrium is assumed anywhere in this construction.

**Boundary case.** In a second-price auction, let every bidder use the halved bid $s_i(v)=v/2$. The highest bidder still wins, so the *winner* is selected exactly as under truthful bidding. The induced direct rule is nevertheless not the identity: the winner pays half the second-highest value. "Same winner" compares one coordinate of the outcome; outcome equality compares all of them.

**Formal anchors.** Statement page [Game with incomplete information, dominant-strategy and ex-post Nash equilibria](../../../blueprint/roadmap/GameTheory/mechanism-design/indirect-mechanisms-and-ex-post-implementation/game-with-incomplete-information-dominant-strategy-and-ex-post-nash-equilibria.md).

**Exercises.** [1.1 Payoffs from transfers](problem-sets.md#exercise-11-payoffs-from-a-transfer-vector), [1.2 The induced direct rule](problem-sets.md#exercise-12-the-strategy-induced-direct-rule), [1.3 Halved bids](problem-sets.md#exercise-13-boundary-halved-bids).

## Lesson 2. Timing of information and participation

**Objectives.** Prove the chain *dominant $\Rightarrow$ ex post $\Rightarrow$ interim* for private values under a common prior. Compare interim deviations with ex-ante deviations that are complete type-contingent plans, and model ex-post, interim and ex-ante participation as three different constraints.

**Builds on.** Lesson 1, with [`IsDominantStrategyIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md) and [`QuasilinearMechanism`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L90). Reading: AGT §§9.4.2 and 9.6.1; Myerson (1979) §2, equations (5)–(6).

**Model.** Finite type sets and a prior $\pi$ on $\Theta=\prod_i\Theta_i$ with $\pi(\theta)\ge0$ and $\sum_\theta \pi(\theta)=1$. Write $\pi_i(\theta_i)$ for the marginal. For an outcome map $h:\Theta\to O$, the library's interim utility is the **unnormalized** sum
$$\mathrm{IU}_i(\theta_i; h) = \sum_{\theta:\,\theta_i \text{ fixed}} \pi(\theta)\, u_i(\theta, h(\theta)),$$
[`interimUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/interim-utility.md). When $\pi_i(\theta_i)>0$, dividing by $\pi_i(\theta_i)$ gives the conditional expected utility of Myerson's (5). When $\pi_i(\theta_i)=0$ the sum is $0$, every interim constraint at $\theta_i$ reads $0\le0$, and there is no conditional-utility interpretation at all. Note that [`interimUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/interim-utility.md) allows the utility to depend on the whole type profile; the private-values results below specialize it to $u_i(\theta_i,\cdot)$.

A pure profile $s$ is a *Bayes–Nash equilibrium* ([`IsBayesNash`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-nash.md)) if no type gains in interim utility by a unilateral change of action; a direct mechanism is *Bayesian incentive compatible* ([`IsBayesIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-incentive-compatible.md)) if truthful reporting is one. Both predicates take the proofs that $\pi\ge0$ and $\sum\pi=1$ as arguments: with the zero prior every profile would qualify.

**Proposition 2.1** (the timing chain, private values).
(a) A dominant-strategy profile is an ex-post Nash equilibrium.
(b) An ex-post Nash equilibrium is a Bayes–Nash equilibrium for every prior.

**In Lean.** In the library: [`IsDominantStrategyProfile.isExPostNash`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/ExPostNash.lean#L54) ((a)). In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin: [`IsExPostNash.isBayesNash`](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/InformationTiming.lean#L57) ((b), for every prior on a finite type space).

*Proof idea.* (a) is Proposition 1.1 applied at every $\theta$: [`IsDominantStrategyProfile.isExPostNash`](../../../blueprint/roadmap/GameTheory/mechanism-design/indirect-mechanisms-and-ex-post-implementation/is-ex-post-nash-2.md). For (b), fix $i$, a type $\theta_i^{\star}$ and a deviation $a$. For every $\theta$ with $\theta_i=\theta_i^{\star}$ the ex-post inequality gives $u_i(\theta_i^{\star}, g(s(\theta)[i\mapsto a])) \le u_i(\theta_i^{\star}, g(s(\theta)))$. Multiply by $\pi(\theta)\ge0$ and sum over those $\theta$. Only nonnegativity of the weights is used, which is why the step works for every prior and why it fails for a signed weight function. The library proves the composite *dominant $\Rightarrow$ Bayes–Nash* as [`isBayesNash_of_isDominantStrategyProfile`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-nash-of-is-dominant-strategy-pr.md), and the direct-mechanism version as [`isBayesIncentiveCompatible_of_isDominantStrategyIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-incentive-compatible-of-is-domi.md). Part (b) as stated is proved here.

For direct mechanisms, ex-post Nash of truthful reporting is the same as dominant-strategy incentive compatibility, [`isExPostNash_truthful_iff`](../../../blueprint/roadmap/GameTheory/mechanism-design/indirect-mechanisms-and-ex-post-implementation/is-ex-post-nash-truthful-iff.md): when actions are reports, "every type profile of the others" and "every report profile of the others" range over the same set.

**Ex-ante deviations.** An ex-ante deviation of agent $i$ is a complete plan $\sigma_i:\Theta_i\to X_i$, chosen before $i$ learns its type. Its value is $\sum_\theta \pi(\theta)\,u_i(\theta_i, g(s(\theta)[i\mapsto \sigma_i(\theta_i)]))$.

**Proposition 2.2.** *With all type-contingent plans allowed, ex-ante incentive compatibility and interim incentive compatibility (in the unnormalized form) are equivalent. Under full support, $\pi_i>0$, both are equivalent to the conditional form.*

**In Lean.** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin: [`isExAnteIncentiveCompatible_iff`](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/InformationTiming.lean#L97) (ex-ante and interim (unnormalized) incentive compatibility are equivalent). In this directory: [Participation.lean, line 134](Participation.lean#L134) (both are equivalent to the conditional form when every own type has positive marginal mass).

*Proof idea.* The ex-ante value of $\sigma_i$ minus that of $s_i$ is $\sum_{\theta_i}\big[\mathrm{IU}_i(\theta_i;\text{deviate to }\sigma_i(\theta_i)) - \mathrm{IU}_i(\theta_i;\text{follow }s_i)\big]$. If every bracket is $\le0$ the sum is $\le0$. Conversely, a plan that deviates at the single type $\theta_i^{\star}$ makes the sum equal to one bracket. There is no strict hierarchy here: the plans that deviate at one type are themselves ex-ante deviations. A strict gap can appear only if ex-ante deviations are restricted (for example to constant plans). At an off-support type the conditional form is undefined and the unnormalized form is vacuous, so neither constrains that type.

**Participation.** With opt-out utility zero:

- *ex post*: $u_i(\theta_i, f(\theta))\ge0$ at every $\theta$;
- *interim*: the conditional utility of each on-support type is $\ge 0$ (equivalently $\mathrm{IU}_i(\theta_i)\ge0$);
- *ex ante*: $\sum_\theta\pi(\theta)u_i(\theta_i,f(\theta))\ge0$.

Each implies the next by summing with nonnegative weights. Neither converse holds: Exercise 2.2 has a type whose utility is $-1$ in one state and whose interim utility is positive.

**Boundary case.** A profile can be ex-post Nash although some player has a profitable response to an opponent action outside the image of the opponent's strategy. In the coordination game with payoff $1$ on matching and $0$ otherwise, and trivial type sets, $s=(\text{left},\text{left})$ is ex-post Nash, but against "right", which the opponent never plays, the best response is "right". So ex post is strictly weaker than dominant.

**Formal anchors.** [`isExPostNash_iff`](../../../blueprint/roadmap/GameTheory/mechanism-design/indirect-mechanisms-and-ex-post-implementation/is-ex-post-nash-iff.md).

**Exercises.** [2.1 A two-state conditional utility](problem-sets.md#exercise-21-a-two-state-conditional-utility), [2.2 Losses that average to a gain](problem-sets.md#exercise-22-an-ex-post-loss-with-a-positive-interim-utility), [2.3 Ex post is not dominant](problem-sets.md#exercise-23-boundary-ex-post-nash-without-dominance).

## Lesson 3. Revelation

**Objectives.** Given one specified dominant-strategy profile, or one pure Bayes–Nash equilibrium with finite types, construct a direct mechanism whose truthful play reproduces **that** equilibrium's alternative and payments at every type profile.

**Builds on.** Lessons 1–2, with [`IsDominantStrategyProfile`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-profile.md) and [`IsBayesNash`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-bayes-nash.md). Reading: AGT Propositions 9.25 and 9.44; Myerson (1981) Lemma 1.

**Theorem 3.1** (revelation principle, dominant strategies). *If $s$ is a dominant-strategy profile of $g$, then $f(\theta)=g(s(\theta))$ is dominant-strategy incentive compatible, and its truthful outcome at every $\theta$ is $g(s(\theta))$.*

**In Lean.** In the library: [`revelationPrinciple_dominantStrategy`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L98) (the theorem).

*Proof idea.* The only computation is a commuting square: playing $s$ on the report profile $\theta[i\mapsto\theta_i']$ gives the action profile $s(\theta)[i\mapsto s_i(\theta_i')]$. So a lie $\theta_i'$ in $f$ is the deviation to the action $s_i(\theta_i')$ in $g$, which dominance rules out. Outcome equality holds by definition of $f$. Library: [`revelationPrinciple_dominantStrategy`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-dominant-strategy.md). For quasilinear single-parameter mechanisms, [`QuasilinearMechanism.isDSIC_ofStrategies`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L265).

**Theorem 3.2** (revelation principle, Bayes–Nash, pure strategies). *If $s$ is a pure Bayes–Nash equilibrium of $g$ for the prior $\pi$, then $f(\theta)=g(s(\theta))$ is Bayesian incentive compatible for $\pi$.*

**In Lean.** In the library: [`revelationPrinciple_bayesNash`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L163) (the theorem, pure strategies).

*Proof idea.* The same commuting square, applied inside the interim sum term by term. Library: [`revelationPrinciple_bayesNash`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-bayes-nash.md). Myerson's version also allows mixed strategies; this statement covers pure strategies, with an arbitrary outcome set, which may itself consist of lotteries.

**What the principle does not say.** It reproduces one specified equilibrium. It does not say that the direct mechanism has no other equilibria, nor that the original mechanism had a unique one. In a game where every payoff is constant, every profile is an equilibrium; a direct simulation of one of them reproduces that one only.

**Formal anchors.** [`QuasilinearMechanism.isDSIC_iff_isDominantStrategyIncentiveCompatible`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L208). Overview [Revelation principle](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/README.md).

**Exercises.** [3.1 Both payment coordinates](problem-sets.md#exercise-31-both-payment-coordinates), [3.2 A non-identity encoding](problem-sets.md#exercise-32-simulating-a-non-identity-encoding), [3.3 Many equilibria](problem-sets.md#exercise-33-boundary-a-constant-payoff-game).

## Lesson 4. Efficient allocation and Groves payments

**Objectives.** Derive dominant-strategy incentive compatibility of Groves mechanisms from one payoff identity, state the exact participation test, and see why additive fees preserve truthfulness but not participation.

**Builds on.** Lesson 1, with [`IsDominantStrategyIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md). Reading: AGT Definitions 9.16 and 9.19, Theorem 9.17, Lemma 9.20.

**Model.** Finitely many agents; a set $A$ of alternatives that does **not** depend on reports; valuations $v_i:A\to\mathbb{R}$ (any real function is a legal report). Welfare is $W(v,a)=\sum_i v_i(a)$ ([`VCG.welfare`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/welfare.md)). An *efficient* choice rule satisfies $W(v,f(v))\ge W(v,a)$ for every reported profile $v$ and every $a$. A *Groves payment* is
$$p_i(v) = h_i(v_{-i}) - \sum_{j\ne i} v_j(f(v)),$$
[`VCG.grovesPayment`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/groves-payment.md), where $h_i$ does not depend on $i$'s own report ([`VCG.IndependentOfOwn`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/independent-of-own.md)).

**The payoff identity.** For the truthful profile $v$ and any report $w$ of agent $i$, with $v' = v[i\mapsto w]$,
$$v_i(f(v')) - p_i(v') = \underbrace{v_i(f(v')) + \textstyle\sum_{j\neq i} v_j(f(v'))}_{W(v,\,f(v'))} - h_i(v_{-i}).$$
The others' welfare does not see $i$'s report ([`VCG.othersWelfare_update`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/others-welfare-update.md)) and neither does $h_i$.

**Theorem 4.1** (Vickrey–Clarke–Groves). *An efficient choice rule with Groves payments is dominant-strategy incentive compatible.*

**In Lean.** In the library: [`VCG.grovesPayment_truthful`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/VCG.lean#L108) (the Groves payment at the truthful profile); [`VCG.isIncentiveCompatible_groves`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/VCG.lean#L120) (the theorem).

*Proof.* By the identity, truthful reporting yields $W(v,f(v))-h_i(v_{-i})$ and the report $w$ yields $W(v,f(v'))-h_i(v_{-i})$; efficiency at the true profile compares the two. Library: [`VCG.grovesPayment_truthful`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/groves-payment-truthful.md) (pointwise), [`VCG.isIncentiveCompatible_groves`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md). Efficiency is needed at every **reported** profile because the theorem quantifies over every true profile.

**Clarke's pivot.** With finitely many alternatives, $A$ nonempty, take $h_i(v_{-i}) = \max_b\sum_{j\ne i}v_j(b)$ ([`VCG.clarkePivot`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/clarke-pivot.md), [`VCG.clarkePivot_independent`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/clarke-pivot-independent.md), [`VCG.isIncentiveCompatible_clarke`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-clarke.md)). Agent $i$ then pays the welfare loss it imposes on the others, which is $\ge 0$ ([`VCG.clarkePayment_nonneg`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/clarke-payment-nonneg.md)).

**Participation, exactly.** By the identity, the truthful utility of agent $i$ is $W(v,f(v)) - h_i(v_{-i})$. Hence

> *agent $i$ participates (truthful utility $\ge 0$) if and only if $h_i(v_{-i}) \le W(v, f(v))$, the achieved total welfare.*

For Clarke's pivot this holds whenever all valuations are nonnegative, because $\sum_{j\ne i}v_j(b)\le W(v,b)\le W(v,f(v))$ when $v_i(b)\ge0$: that is [`VCG.clarke_utility_nonneg`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/clarke-utility-nonneg.md). Nonnegativity is sufficient, not necessary: with two alternatives $N, B$ and valuations $v_1=(v_1(N),v_1(B))=(0,0)$, $v_2=(-1,1)$, both agents pass the test although $v_2$ has a negative entry (Exercise 4.3).

**Fees.** Add $c_i(v_{-i})$ to every payment of agent $i$. The new pivot $h_i+c_i$ still ignores $i$'s report, so truthfulness is preserved, and subtracting the fee shows the converse. Participation is not preserved: the test becomes $h_i+c_i\le W$. Added to Clarke's pivot, a positive constant fee already violates it for an agent of value zero, even when all valuations are nonnegative.

**No uniqueness without more structure.** Payments that make an efficient rule truthful are not unique in general: adding $c_i(v_{-i})$ is one source of freedom, and on disconnected domains there are others. The Green–Laffont–Holmström theorem needs normalization and domain restrictions; see the statement page below.

**Formal anchors.** [`VCG.othersWelfare`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/others-welfare.md), [`VCG.welfare_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/welfare-eq.md), [`VCG.IsIncentiveCompatible`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible.md), [`VCG.grovesPayment_clarke_bool`](../../../blueprint/roadmap/GameTheory/mechanism-design/computing-clarke-payments-with-two-outcomes/groves-payment-clarke-bool.md). Statement pages [Efficiency and truthfulness do not imply budget balance](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vcg-is-not-budget-balanced.md) and [Green–Laffont–Holmström uniqueness](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/green-laffont-holmstr-m-uniqueness-of-groves-mechanisms.md).

**Exercises.** [4.1 The externality of a binary decision](problem-sets.md#exercise-41-the-externality-of-a-binary-public-decision), [4.2 Every unilateral report, with a fee](problem-sets.md#exercise-42-every-unilateral-report-in-a-finite-instance), [4.3 Fees and participation](problem-sets.md#exercise-43-boundary-fees-preserve-truthfulness-not-participation).

## Lesson 5. One item, Vickrey and reserves

**Objectives.** Derive the second-price payment as a Clarke payment; add a reserve price $r$ and prove truthfulness and participation for nonnegative values and bids, including ties, a bid equal to the reserve, and a single bidder; see that a profit-maximizing seller may withhold the item although selling would create value.

**Builds on.** Lessons 3–4, with [`revelationPrinciple_dominantStrategy`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-dominant-strategy.md) and [`VCG.isIncentiveCompatible_groves`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md). Reading: AGT Proposition 9.13 and §9.3.5.1; Roughgarden, Lecture 2 (Claims 4.1–4.2, Theorem 5.1) and Lecture 5 §3.

**Second price as Clarke.** Alternatives are the possible winners; the bid vector $t$ gives agent $i$ value $t_i$ if it wins and $0$ otherwise ([`VCG.singleItem`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/single-item.md)). The welfare of "$a$ wins" is $t_a$, so an efficient rule picks a highest bid. With nonnegative bids, the Clarke pivot of agent $i$ is the highest other bid, and the Clarke payment of the winner is that bid; losers pay $0$ ([`VCG.grovesPayment_singleItem`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/groves-payment-single-item.md)). Vickrey's theorem follows from Theorem 4.1: [`VCG.secondPrice_truthful`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/second-price-truthful.md). Read its hypotheses: **at least two agents**, a winner rule that picks a highest bid, nonnegative values and bids.

The library also has the auction as a quasilinear mechanism, [`QuasilinearMechanism.vickrey`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L285), with the least index among the highest bids winning ([`vickreyWinner`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-winner.md)) and paying the highest other bid, or $0$ if there is no other bidder ([`vickreyPrice`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-price.md)). It is truthful, individually rational and normalized for every positive number of bidders: [`QuasilinearMechanism.vickrey_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L358), [`QuasilinearMechanism.vickrey_isIndividuallyRational`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L379), [`QuasilinearMechanism.vickrey_isNormalized`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L395). The first-price auction is not truthful: [`QuasilinearMechanism.firstPrice_not_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L457).

**A reserve price.** Fix $r\ge0$. If the highest bid is below $r$, do not sell. Otherwise the least index among the highest bids wins and pays $\max(r, \text{highest other bid})$, with the highest other bid read as $0$ when there is no other bidder. A bid equal to $r$ can win. The allocation is a unit vector or the zero vector, so the feasible set must contain the zero allocation.

**Theorem 5.1.** *For nonnegative values and bids, the reserve auction is dominant-strategy incentive compatible and individually rational, for any number $n\ge1$ of bidders.*

**In Lean.** In a pull request at commit `f029b95`, not merged at the snapshot: [`PersonalizedReserve.lazyReserve_const_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/f029b958e787d045da86a48b316cb7f899f70365/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean#L462) (dominant-strategy incentive compatibility for a common reserve $r\ge0$ and any number of bidders); [`PersonalizedReserve.eagerReserve_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/f029b958e787d045da86a48b316cb7f899f70365/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean#L333) (the same for the rule that applies the reserve first); [`PersonalizedReserve.eagerReserve_isIndividuallyRational`](https://github.com/facebookresearch/atlas-lean/blob/f029b958e787d045da86a48b316cb7f899f70365/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean#L327) (individual rationality); [`PersonalizedReserve.eagerReserve_const_alloc_eq_lazy`](https://github.com/facebookresearch/atlas-lean/blob/f029b958e787d045da86a48b316cb7f899f70365/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean#L438) (with a common reserve the two rules allocate alike); [`PersonalizedReserve.eagerReserve_const_pay_eq_lazy`](https://github.com/facebookresearch/atlas-lean/blob/f029b958e787d045da86a48b316cb7f899f70365/MathlibExt/GameTheory/MechanismDesign/PersonalizedReserve.lean#L449) (and charge alike). In this directory: [CommonReserve.lean, line 35](CommonReserve.lean#L35) (both, for the course's reserve auction).

*Proof idea.* Fix bidder $i$ and the others' bids. Let $c=\max(r,\max_{j\neq i}b_j)$. Then $i$ wins if $b_i>c$, loses if $b_i<c$, and at $b_i=c$ wins exactly when the tie rule favors it (no other bidder at $c$ with a smaller index, or $c=r$ above every other bid). When $i$ wins, it pays $c$, whatever its bid. So bidder $i$ faces a take-it-or-leave-it price $c$ with a tie rule at $b_i=c$. Bidding the value $v$ wins exactly when $v - c$ is positive (and possibly at $v=c$, where winning and losing both give $0$), so it attains $\max(0, v-c)$, the best utility any bid can give; and it never wins at a price above $v$. That is truthfulness and participation together. With $r=0$ and nonnegative bids the item is always sold and the rule is the Vickrey auction.

**Why reserves cost welfare.** A single bidder with value uniform on $[0,1]$ facing posted price $1/2$ is revenue-optimal among incentive-compatible, individually rational mechanisms ([`SingleParameter.integral_payment_mul_density_le_postedPrice`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-payment-mul-density-le-posted-p.md), with virtual value $2t-1$; Lesson 9). The item is withheld whenever $v<1/2$, although every value is positive: expected welfare falls from $1/2$ (always sell) to $\int_{1/2}^1 v\,dv = 3/8$.

**Formal anchors.** [`VCG.welfare_singleItem`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/welfare-single-item.md), [`VCG.secondPricePayment`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/second-price-payment.md), [`vickreyUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-utility.md), [`QuasilinearMechanism.firstPrice`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L424), [`SingleParameter.postedPriceAlloc`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/posted-price-alloc.md), [`SingleParameter.postedPricePayment`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/posted-price-payment.md). Statement page [Single-parameter quasilinear mechanisms: model, DSIC and IR](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md).

**Exercises.** [5.1 Tied highs and an equal reserve](problem-sets.md#exercise-51-tied-highs-equal-reserve-one-bidder), [5.2 Truthfulness of the reserve auction](problem-sets.md#exercise-52-the-reserve-auction-is-truthful-and-individually-rational), [5.3 Profitable withholding](problem-sets.md#exercise-53-boundary-profit-maximization-withholds).

[Course home](README.md) · Next: [Single-parameter mechanisms](single-parameter.md)
