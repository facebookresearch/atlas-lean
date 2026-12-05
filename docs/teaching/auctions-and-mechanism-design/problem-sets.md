# Problem sets

[Course home](README.md) · Previous: [Frontier](frontier.md)

Each lesson has three exercises: a **basic** computation, a **synthesis** proof that combines the lesson with earlier ones, and a **boundary** case that shows which hypothesis is doing the work. Attempt each before reading its solution. A solution earns credit only if it names the hypotheses it uses.

## Problem set 1: rules and games

[Back to Lesson 1](foundations.md#lesson-1-from-a-rule-to-a-game)

### Exercise 1.1. Payoffs from a transfer vector

*Basic.* Three agents; the mechanism chooses an alternative $a$ that they value at $(5,3,0)$ and charges the transfer vector $\tau=(2,-1,1)$, where $\tau_i$ is paid by agent $i$ to the seller. Compute each agent's utility and the seller's revenue. Which agents would rather opt out, if opting out gives utility $0$?

**Solution.** Utility is value minus payment: $(5-2,\ 3-(-1),\ 0-1)=(3,4,-1)$. Agent 2 receives a subsidy of $1$. The seller collects $\sum_i\tau_i=2$. Agent 3 has negative utility and would opt out; a mechanism that keeps agent 3 must give it at least $0$, which is a participation constraint, not an incentive constraint.

**Checked in Lean:** In this directory, [utilities and revenue](Foundations.lean#L35).

### Exercise 1.2. The strategy-induced direct rule

*Synthesis.* In the *doubling auction* each bidder submits $x_i\ge0$; the least index among the highest submissions wins and pays **twice** the highest other submission ($0$ if alone). (a) Show that $s_i(v)=v/2$ is a dominant strategy for values $v\ge0$. (b) Construct the direct rule $f(\theta)=g(s(\theta))$ and prove it is feasible and agrees with $g(s(\theta))$ in the alternative and in both payment coordinates at every profile. (c) Identify $f$.

**Solution.** (a) Submitting $x$ in the doubling auction gives exactly the outcome of bidding $2x$ in a second-price auction with the same tie rule, because "highest" and "least index" are invariant under doubling and the price $2\max_{j\ne i}x_j$ is the second-price price of the doubled bids. Truthful bidding is dominant there ([`QuasilinearMechanism.vickrey_isDSIC`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L358)), so submitting half the value is dominant here. (b) $f(\theta)=g(\theta/2)$ has a unit-vector allocation at every profile, since $g$ does; at every $\theta$ both the winner and the payment vector of $f(\theta)$ are those of $g(s(\theta))$ by definition, and that equality must be checked coordinate by coordinate: loser pays $0$, winner pays $2\cdot\max_{j\ne i}\theta_j/2$. (c) The winner pays the highest other value: $f$ is the Vickrey auction. In the library, the same construction is [`QuasilinearMechanism.ofStrategies`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L131) with [`QuasilinearMechanism.toDirect_ofStrategies`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L140). It rounds negative bids to $0$, as a library test checks ([QuasilinearMechanism tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L49)).

**Checked in Lean:** In this directory, [the induced direct rule is dominant-strategy incentive compatible](Foundations.lean#L70); [doubled messages give twice the second price](Foundations.lean#L79).

### Exercise 1.3. Boundary: halved bids

In the ordinary second-price auction, let everyone use $s_i(v)=v/2$. Show that the winner is selected as under truthful bidding, but that the induced direct rule is not the Vickrey auction and that $s$ is not a dominant-strategy profile.

**Solution.** Halving preserves the order of bids and the tie rule, so under these strategies the bidder with the highest value wins. The winner pays half the second-highest value, so the payment coordinate differs from Vickrey's whenever the second-highest value is positive. Dominance fails: a bidder with value $1$ bidding $1/2$ against an opposing bid of $0.8$ loses and gets $0$, while bidding $1$ wins at price $0.8$ and gets $0.2$. Dominance quantifies over every opposing action, including $0.8$ whether or not it is $s_j$ of some type.

**Checked in Lean:** In this directory, [bidding 1 beats bidding half against 4/5](Foundations.lean#L109).

## Problem set 2: timing and participation

[Back to Lesson 2](foundations.md#lesson-2-timing-of-information-and-participation)

### Exercise 2.1. A two-state conditional utility

*Basic.* Two agents with types in $\{L,H\}$ and joint prior $\pi(L,L)=0.3$, $\pi(L,H)=0.2$, $\pi(H,L)=0.1$, $\pi(H,H)=0.4$. Agent 1's utility is $2$ at $(L,L)$, $-1$ at $(L,H)$, $1$ at $(H,L)$ and $0$ at $(H,H)$. Compute agent 1's conditional utility at each type, the library's unnormalized interim utility, and the ex-ante utility.

**Solution.** $\pi_1(L)=0.5$, with $\Pr[H\mid L]=0.4$: conditional utility $0.6\cdot2+0.4\cdot(-1)=0.8$. The unnormalized sum ([`interimUtility`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/interim-utility.md)) is $0.3\cdot2+0.2\cdot(-1)=0.4=\pi_1(L)\cdot0.8$. At $H$: $\Pr[L\mid H]=0.2$, conditional utility $0.2$, unnormalized $0.1$. Ex ante: $0.4+0.1=0.5$, the expectation of the conditional utilities. The prior is correlated, so conditioning on the own type changes the opponent's law; using the marginal $(0.4,0.6)$ of the opponent instead would give $0.4\cdot2+0.6\cdot(-1)=0.2$ at $L$, a different number.

**Checked in Lean:** In this directory, [unnormalized interim and ex-ante utilities](Participation.lean#L106); [conditional utilities](Participation.lean#L112).

### Exercise 2.2. An ex-post loss with a positive interim utility

*Synthesis.* Two agents, each with an independent fair binary type; nothing is allocated. Agent 0 pays $1$ if agent 1 **reports** high and receives $3$ if agent 1 reports low; agent 1 pays nothing. (Agents are numbered from $0$ here, as in the Lean file.) Evaluate utilities at truthful reports, so that agent 1's report equals its type. (a) Show that the mechanism is dominant-strategy incentive compatible. (b) Show that agent 0 passes the interim and ex-ante participation tests but not the ex-post test. (c) Using the prior of Exercise 2.1, give utilities for which a type fails the interim test while the agent passes the ex-ante test.

**Solution.** (a) No agent's report affects its own transfer, so every report gives the same utility. (b) Whatever its own type, agent 0 faces $-1$ or $+3$ with probability $\tfrac12$ each: conditional utility $1>0$ for both types and ex-ante utility $1$; at the profile where agent 1 is high and reports truthfully, the realized utility is $-1<0$. Agent 1 has utility $0$ everywhere. (c) Keep $2,-1$ at type $L$ and use $1$ at $(H,L)$ and $-\tfrac12$ at $(H,H)$: the unnormalized interim utility at $H$ is $0.1-0.2=-0.1<0$, while the ex-ante utility is $0.4-0.1=0.3\ge0$. Ex post $\Rightarrow$ interim $\Rightarrow$ ex ante, and neither arrow reverses.

**Checked in Lean:** In this directory, [(a)](Participation.lean#L55); [(b)](Participation.lean#L80); [(c)](Participation.lean#L122).

### Exercise 2.3. Boundary: ex-post Nash without dominance

Two players with trivial type sets choose left or right and get $1$ if they match, $0$ otherwise. Show that (left, left) is an ex-post Nash equilibrium but not a dominant-strategy profile.

**Solution.** At the only type profile, a unilateral switch from (left, left) loses $1$, so the profile is Nash, hence ex-post Nash. Against the action right, which the opponent never plays, left earns $0$ and right earns $1$, so left is not dominant. The same counterexample is in the library's tests: [ExPostNashTests.lean](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/ExPostNashTests.lean#L31).

**Checked in Lean:** In the library's tests, [ex-post Nash](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/ExPostNashTests.lean#L25); [not dominant](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/ExPostNashTests.lean#L31).

## Problem set 3: revelation

[Back to Lesson 3](foundations.md#lesson-3-revelation)

### Exercise 3.1. Both payment coordinates

*Basic.* Let $g$ be the doubling auction of Exercise 1.2 and $s_i(v)=v/2$ its dominant strategies. At $\theta=(0.3,0.7)$ compute the outcome of $g(s(\theta))$ and of the mistaken simulation $g(\theta)$, which forgets to apply the strategies. Which coordinates agree?

**Solution.** $g(s(\theta))=g(0.15,0.35)$: bidder 2 wins and pays $0.3$; payment vector $(0,0.3)$. $g(\theta)=g(0.3,0.7)$: bidder 2 wins and pays $0.6$; payment vector $(0,0.6)$. The winner and bidder 1's payment agree; bidder 2's payment does not. Outcome equality means equality of all coordinates.

**Checked in Lean:** In this directory, [both payment vectors](Foundations.lean#L94).

### Exercise 3.2. Simulating a non-identity encoding

*Synthesis.* Use Theorem 3.1 to show that the direct rule of Exercise 1.2 is dominant-strategy incentive compatible, and check the conclusion directly at the profile $\theta=(0.3,0.7)$ against the misreport $0.9$ by bidder 1.

**Solution.** $s_i(v)=v/2$ is a dominant-strategy profile of the doubling auction (Exercise 1.2), so by [`revelationPrinciple_dominantStrategy`](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/revelation-principle-dominant-strategy.md) the rule $f(\theta)=g(s(\theta))$ is truthful. At $(0.3,0.7)$ bidder 1 loses and gets $0$. Reporting $0.9$ makes $f$ play $x=(0.45,0.35)$: bidder 1 wins and pays $2\cdot0.35=0.7$, utility $0.3-0.7=-0.4<0$. The library's tests check another non-identity encoding: agents announce the negation of their type in a mechanism that flips every announcement, and the revelation principle returns the identity rule ([RevelationPrinciple tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/RevelationPrinciple.lean#L25)).

**Checked in Lean:** In this directory, [the simulated rule is truthful](Foundations.lean#L70); [the misreport 0.9 gives -0.4](Foundations.lean#L104).

### Exercise 3.3. Boundary: a constant-payoff game

In a two-player game where every payoff is $0$, list the Nash equilibria. Simulate the equilibrium (left, left) in a direct mechanism with trivial types. Does the direct mechanism reproduce the equilibrium (right, right)?

**Solution.** Every one of the four profiles is a Nash equilibrium. The direct simulation of (left, left) always outputs (left, left); truthful play in it reproduces that equilibrium and no other. The revelation principle reproduces one **specified** equilibrium; it implies nothing about the set of equilibria of either mechanism.

**Checked in Lean:** In this directory, [four equilibria; the simulated rule's only outcome](WorkedDetails.lean#L45).

## Problem set 4: Groves payments

[Back to Lesson 4](foundations.md#lesson-4-efficient-allocation-and-groves-payments)

### Exercise 4.1. The externality of a binary public decision

*Basic.* Three agents decide whether to build ($B$) or not ($N$). Values for $B$ are $(4,-1,-2)$; values for $N$ are $0$. Compute the efficient decision, each agent's Clarke payment and utility, and check the participation test of Lesson 4.

**Solution.** $W(B)=1>W(N)=0$, so build. Agent 1: without agent 1 the others prefer $N$ (welfare $0$ against $-3$), so agent 1 pays $0-(-3)=3$, the loss its presence imposes on the others; utility $4-3=1$. Agent 2: the others' best is $B$ with welfare $2$, and at $B$ they get $2$, so agent 2 pays $0$; utility $-1$. Agent 3 likewise pays $0$; utility $-2$. Test: $h_1=0\le1$, $h_2=2>1$, $h_3=3>1$; truthful utility is $W-h_i$, giving $1,-1,-2$. Negative valuations make participation fail for agents 2 and 3. The library's tests check the two-agent project of the budget-balance page in the same way, including a pivotal payment of $1$ at reports $(-2,1)$ ([VCGBudgetBalanceCounterexample tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VCGBudgetBalanceCounterexample.lean#L55)).

**Checked in Lean:** In this directory, [Clarke payments (3,0,0) and utilities (1,-1,-2)](PublicDecision.lean#L59).

### Exercise 4.2. Every unilateral report in a finite instance

*Synthesis.* Two agents decide whether to build ($B$) or not ($N$). Agent $i$'s value for $B$ is $\theta_i\in\{-2,1,3\}$ and for $N$ is $0$. The mechanism builds exactly when the two **reports** sum to a positive number, so a reported welfare tie does not build; under truthful reports it builds when $\theta_1+\theta_2>0$. (a) Tabulate Clarke payments at all nine profiles. (b) Check every unilateral report: $9$ true profiles, $2$ agents, $3$ reports each ($54$ rows, $36$ of them misreports). (c) Add the opponents-only fee $c_i=\theta_{-i}$ and recheck (b). (d) Give a valuation profile with a negative entry where everyone passes the participation test.

**Solution.** (a) With reports $\theta$, the Clarke payment of $i$ is $\max(0,\theta_{-i})-\theta_{-i}\mathbf 1[\text{build}]$. It is nonzero only when $i$ is pivotal:

| Profile | Decision | Payments | Truthful utilities |
| --- | --- | --- | --- |
| $(-2,-2)$ | $N$ | $(0,0)$ | $(0,0)$ |
| $(-2,1)$ | $N$ | $(1,0)$ | $(-1,0)$ |
| $(-2,3)$ | $B$ | $(0,2)$ | $(-2,1)$ |
| $(1,1),(1,3),(3,1),(3,3)$ | $B$ | $(0,0)$ | values |
| $(1,-2)$, $(3,-2)$ | by symmetry | $(0,1)$, $(2,0)$ | $(0,-1)$, $(1,-2)$ |

(b) Theorem 4.1 proves that no misreport is profitable. The table lists each agent's utility from reporting $-2$, $1$ and $3$ at every true profile, with the truthful report in bold; no entry exceeds the bold one. For example, at $(-2,1)$ agent 1 blocks the project and pays $1$; misreporting $1$ or $3$ builds and leaves it with $-2$, worse than $-1$.

| Profile | Agent | Report $-2$ | Report $1$ | Report $3$ |
| --- | --- | --- | --- | --- |
| $(-2,-2)$ | 1 | **$0$** | $0$ | $-4$ |
| $(-2,-2)$ | 2 | **$0$** | $0$ | $-4$ |
| $(-2,1)$ | 1 | **$-1$** | $-2$ | $-2$ |
| $(-2,1)$ | 2 | $0$ | **$0$** | $-1$ |
| $(-2,3)$ | 1 | **$-2$** | $-2$ | $-2$ |
| $(-2,3)$ | 2 | $0$ | $0$ | **$1$** |
| $(1,-2)$ | 1 | $0$ | **$0$** | $-1$ |
| $(1,-2)$ | 2 | **$-1$** | $-2$ | $-2$ |
| $(1,1)$ | 1 | $-1$ | **$1$** | $1$ |
| $(1,1)$ | 2 | $-1$ | **$1$** | $1$ |
| $(1,3)$ | 1 | $1$ | **$1$** | $1$ |
| $(1,3)$ | 2 | $-1$ | $3$ | **$3$** |
| $(3,-2)$ | 1 | $0$ | $0$ | **$1$** |
| $(3,-2)$ | 2 | **$-2$** | $-2$ | $-2$ |
| $(3,1)$ | 1 | $-1$ | $3$ | **$3$** |
| $(3,1)$ | 2 | $1$ | **$1$** | $1$ |
| $(3,3)$ | 1 | $3$ | $3$ | **$3$** |
| $(3,3)$ | 2 | $3$ | $3$ | **$3$** |

(c) The fee depends only on the other report, so every comparison in (b) shifts both sides by the same amount and truthfulness survives. (d) With valuations $v_1=(v_1(N),v_1(B))=(0,0)$ and $v_2=(-1,1)$: build, $W=1$, $h_1=\max_av_2(a)=1\le1$, $h_2=\max_av_1(a)=0\le1$; utilities $0$ and $1$. Nonnegative valuations are sufficient for Clarke participation, not necessary.

**Checked in Lean:** In this directory, [(a) table payments are the actual Clarke payments](PublicDecision.lean#L49); [(b), (c) all 54 report rows under both fee regimes](PublicDecision.lean#L40); [(d)](PublicDecision.lean#L69).

### Exercise 4.3. Boundary: fees preserve truthfulness, not participation

(a) Prove that adding $c_i(v_{-i})$ to agent $i$'s Groves payment preserves dominant-strategy incentive compatibility in both directions. (b) Give an example with **nonnegative** valuations where participation fails after such a fee. (c) Two agents choose between competing outcomes $F$ and $T$: agent 0 values $F$ at $x\in\{0,1,2\}$, agent 1 values $T$ at $y\in\{0,1,2\}$ (agents numbered from $0$, as in the Lean file), and $T$ is chosen exactly when the reports satisfy $x<y$. Add to each Clarke payment the opponent's reported value and evaluate agent 0 at $(0,2)$, including the participation test.

**Solution.** (a) The new payment is a Groves payment with pivot $h_i+c_i$, which ignores $i$'s report, so Theorem 4.1 applies ([`VCG.isIncentiveCompatible_groves`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)). Subtracting the fee is the same argument with $-c_i$. (b) In Exercise 4.2's project with values for $B$ in $\{0,1,3\}$ and the fee $\theta_{-i}$, at $\theta=(0,3)$ the project is built, agent 1 has Clarke payment $0$ and pays the fee $3$: utility $-3$. A constant fee $c>0$ already gives an agent of value $0$ utility $-c$. (c) At $(0,2)$ the outcome is $T$; agent 0 has value $0$, Clarke payment $0$ and fee $2$, so its utility is $-2$. The Clarke mechanism here charges the agent whose outcome is chosen the other agent's value, and every unilateral report is unprofitable with or without the fee. In the participation test the shifted pivot is $2+2=4$ while the achieved welfare is $0+2=2$, and $4\le2$ fails.

**Checked in Lean:** In this directory, [(b) utility -3](PublicDecision.lean#L79). In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [(a) adding a fee that ignores the agent's report](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/GrovesParticipation.lean#L51); [(c) utility -2](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/GrovesParticipation.lean#L97); [(c) the participation test fails](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/GrovesParticipation.lean#L105).

## Problem set 5: one item

[Back to Lesson 5](foundations.md#lesson-5-one-item-vickrey-and-reserves)

### Exercise 5.1. Tied highs, equal reserve, one bidder

*Basic.* Compute winner, payment and utility of each bidder in the reserve auction (least-index ties, sale when the highest bid is at least $r$): (a) bids and values $(5,5,2)$, $r=3$; (b) $(3,1)$, $r=3$; (c) one bidder with value $4$, $r=3$; (d) one bidder with value $2$, $r=3$; (e) one bidder, $r=0$.

**Solution.** (a) Bidder 1 wins (least index among the tied highs) and pays $\max(3,5)=5$; utilities $(0,0,0)$. (b) Bidder 1 wins at a bid equal to the reserve and pays $3$; utility $0$. (c) Pays $\max(3,0)=3$; utility $1$. (d) No sale. (e) Pays $0$, the convention of [`vickreyPrice`](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vickrey-price.md) for a sole bidder. Without a reserve, the library's tests check tied highs, with bids $(2,2,1)$: the first bidder (index $0$ in Lean) wins and pays $2$ ([Vickrey tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/Mechanisms/Vickrey.lean#L39)), and a sole bidder paying $0$ ([QuasilinearMechanism tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/QuasilinearMechanism.lean#L38)).

**Checked in Lean:** In this directory, [(a)](CommonReserve.lean#L62); [(b)](CommonReserve.lean#L70); [(c)-(e)](CommonReserve.lean#L82).

### Exercise 5.2. The reserve auction is truthful and individually rational

*Synthesis.* Prove Theorem 5.1 in full, including ties at the critical price.

**Solution.** Fix $i$ and the others' bids; let $m=\max_{j\ne i}b_j$ ($0$ if none) and $c=\max(r,m)$. *Winning region:* $i$ wins if $b_i>c$; loses if $b_i<c$; at $b_i=c$ it wins iff either $c=r>m$ (a sale at the reserve) or $c=m$ and no bidder with a smaller index bids $m$. *Price:* a winner pays $c$, independent of $b_i$. So bidder $i$'s utility from bid $b$ is $(v-c)\mathbf 1[\text{win at }b]$, and the set of winning bids is $(c,\infty)$ or $[c,\infty)$. If $v>c$, bidding $v$ wins and gets $v-c>0$, the most any bid gives. If $v<c$, bidding $v$ loses and gets $0$, while any winning bid gives $v-c<0$. If $v=c$, every bid gives $0$. In each case truthful bidding is optimal and its utility, $\max(0,v-c)$ or $0$, is nonnegative.

**Checked in Lean:** In this directory, [the rule is the library's reserve auction](CommonReserve.lean#L31); [truthful and individually rational for every number of bidders and every reserve r >= 0](CommonReserve.lean#L35).

### Exercise 5.3. Boundary: profit maximization withholds

One bidder, value uniform on $[0,1]$. Show that the posted price $1/2$ maximizes revenue among posted prices, that the library's optimality theorem applies, and compute the welfare lost relative to always selling.

**Solution.** Price $r$ earns $r(1-r)$, maximized at $r=1/2$ with revenue $1/4$. The virtual value is $\varphi(t)=2t-1$, negative below $1/2$ and positive above, so [`SingleParameter.integral_payment_mul_density_le_postedPrice`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-payment-mul-density-le-posted-p.md) says the price $1/2$ beats every incentive-compatible, individually rational mechanism with allocation probabilities in $[0,1]$. The library's tests check the same computation for values uniform on $[0,100]$: price $50$ earns $25$ and no incentive-compatible, individually rational mechanism earns more ([VirtualValuation tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualValuation.lean#L43)). Welfare is $\int_{1/2}^1v\,dv=3/8$ against $1/2$ from always selling: the seller gives up $1/8$ of welfare, which the buyer would have received, to raise revenue from $0$ to $1/4$.

**Checked in Lean:** In this directory, [the bound 1/4 over all incentive-compatible, individually rational mechanisms](Thresholds.lean#L62); [revenue 1/4 and welfare loss 1/8](Thresholds.lean#L74).

## Problem set 6: Myerson's lemma

[Back to Lesson 6](single-parameter.md#lesson-6-single-parameter-characterization)

### Exercise 6.1. Integrating a threshold step

*Basic.* On $[a,b]$ let $Q(s)=\mathbf 1[s\ge c]$ with $a\le c\le b$. Use Theorem 6.1 to find all payment rules making $(Q,P)$ incentive compatible.

**Solution.** $Q$ is monotone, so the mechanism is incentive compatible iff the envelope formula holds. $\int_a^tQ=(t-c)^+$, so $U(t)=U(a)+(t-c)^+$ and $P(t)=tQ(t)-U(t)=c\,\mathbf 1[t\ge c]-U(a)$. The incentive-compatible payments form a one-parameter family indexed by $U(a)$. With $U(a)=0$, a winner pays exactly $c$, whatever its value. The library's tests evaluate the normalized payment of a step at $3$ of height $2$ ([MyersonPaymentStep tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/MyersonPaymentStep.lean#L19)).

**Checked in Lean:** In this directory, [every incentive-compatible payment](Thresholds.lean#L44).

### Exercise 6.2. Recovering the critical bid

*Synthesis.* Let $x:[0,\infty)\to\{0,1\}$ be nondecreasing. Show that the normalized payment $p(b)=b\,x(b)-\int_0^bx$ is $0$ at every bid if $x$ never equals $1$, and otherwise equals $c^{\star}=\inf\{z:x(z)=1\}$ for winning bids and $0$ for losing ones, whether or not the infimum is attained. Apply this to the Vickrey auction and to the reserve auction.

**Solution.** If $x\equiv0$ there is no winning bid, $\int_0^bx=0$ and $p\equiv0$; the infimum of the empty set is not used. Otherwise $c^{\star}\in[0,\infty)$, and either $x(c^{\star})=1$ (the tie at $c^{\star}$ is won) or $x(c^{\star})=0$ (it is lost and the infimum is not attained). For $b<c^{\star}$, $x=0$ on $[0,b]$ and $p(b)=0$. For a winning bid $b\ge c^{\star}$, $x=1$ on $(c^{\star},b]$, so $\int_0^bx=b-c^{\star}$ and $p(b)=b-(b-c^{\star})=c^{\star}$. A losing bid at $b=c^{\star}$ pays $0$. For winning bids this is the step-curve formula of [`myersonPayment_eq_sum_of_step`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment-eq-sum-of-step.md) with one breakpoint; the losing bid at $c^{\star}$ is the direct computation above. The payment is truthful by [`myerson_payment_dsic`](../../../blueprint/roadmap/GameTheory/mechanism-design/myerson-s-lemma-and-revenue-equivalence/myerson-payment-dsic.md). With the others' bids fixed, the Vickrey allocation is a step at the highest other bid, and the reserve auction's is a step at $\max(r,\text{highest other bid})$: Lesson 5's prices are critical bids.

**Checked in Lean:** In this directory, [open and closed thresholds and the empty winning set](Thresholds.lean#L91).

### Exercise 6.3. Boundary: translation and the tie at the threshold

(a) Show that $P$ and $P+k$ are both incentive compatible or both not, and compare their revenue and lowest-type utility. (b) In Exercise 6.1, replace $Q(c)=1$ by $Q(c)=0$. Is the mechanism still incentive compatible, and what changes?

**Solution.** (a) Each incentive inequality $tQ(s)-P(s)\le tQ(t)-P(t)$ has $-k$ added to both sides; a library test checks the constant shift for $Q(t)=t$ ([SingleParameter tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SingleParameter.lean#L41)). $U(a)$ falls by $k$ and revenue rises by $k$ under every distribution of types for which $P$ is integrable. (b) The modified $Q$ is still monotone and has the same integral, so the envelope formula gives the same $U$ and $P(t)=tQ(t)-U(t)$: at $t=c$, $P(c)=0-U(a)$ instead of $c-U(a)$, and the type $c$ gets utility $U(a)$ either way. Incentive compatibility does not determine the allocation at the threshold; the library's tests evaluate a curve that loses the tie at its breakpoint ([MyersonPaymentStep tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/MyersonPaymentStep.lean#L47)).

**Checked in Lean:** In this directory, [(a) for arbitrary Q and P](WorkedDetails.lean#L65); [(a) expected payment rises by k](WorkedDetails.lean#L72); [(b) the threshold type under both conventions](Thresholds.lean#L80). In the library's tests, [(a) the instance Q(t)=t](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SingleParameter.lean#L41).

## Problem set 7: interim rules

[Back to Lesson 7](single-parameter.md#lesson-7-interim-assignment-and-revenue-equivalence)

### Exercise 7.1. The interim payment for $Q(t)=t$

*Basic.* On $[0,1]$ with $U(0)=0$, find the interim payment for $Q(t)=t$. Which auction with two uniform bidders has this interim allocation?

**Solution.** $P(t)=t\cdot t-\int_0^ts\,ds=t^2/2$, and the pair is incentive compatible on $[0,1]$, as a library test checks ([SingleParameter tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SingleParameter.lean#L19)). Any auction that gives the item to the higher of two independent uniform values has $Q(t)=\Pr[t_{-i}<t]=t$, for instance the second-price auction.

**Checked in Lean:** In the library's tests, [the pair is incentive compatible](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SingleParameter.lean#L19).

### Exercise 7.2. Different realized receipts with the same interim rule

*Synthesis.* Two bidders, values independent and uniform on $[0,1]$. Show that the second-price auction (truthful), the first-price auction with $\beta(t)=t/2$ and the all-pay auction with $\beta(t)=t^2/2$ all have $Q(t)=t$ and $P(t)=t^2/2$. Compute the receipts at the profile $(1/4,1)$ and the losing bidder's realized and interim utilities in the all-pay auction.

**Solution.** All three allocate to the higher value, so $Q(t)=t$. Second price: $P(t)=\mathbb{E}[t_{-i}\mathbf 1[t_{-i}<t]]=t^2/2$. First price: $\tfrac t2\cdot t$. All pay: $t^2/2$ always. At $(1/4,1)$ the receipts are $1/4$, $1/2$ and $\tfrac1{32}+\tfrac12=\tfrac{17}{32}$. The losing all-pay bidder realizes $-\tfrac1{32}$; its interim utility is $tQ(t)-P(t)=\tfrac1{16}-\tfrac1{32}=+\tfrac1{32}$. Equal interim rules, different money at the same profile.

**Checked in Lean:** In this directory, [Q(t)=t in all three formats](FormatExercises.lean#L273); [P(t)=t^2/2 in all three formats](FormatExercises.lean#L419). In the library at revision `ed29dbe` of `main`, merged after the revision these pages otherwise pin, [receipt 1/4](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L110); [receipt 1/2](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L122); [receipt 17/32](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L126); [realized -1/32](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L140); [interim +1/32](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L144).

### Exercise 7.3. Boundary: different ex-post rules and correlated values

(a) Two bidders with values independent and uniform on $[0,1]$; write $\bar t=\max(0,\min(t,1))$ for a report clipped to $[0,1]$, so that every formula below is a probability at **every** profile. Rule $A$: $p_i(t)=\tfrac14+\tfrac{\bar t_i}4$. Rule $B$: $p_i(t)=\tfrac14+\tfrac{\bar t_i}4+\tfrac{1/2-\bar t_{-i}}4$. Show that both are single-item feasible, have the same interim allocations, and differ ex post. With payments $x_i=t_i^2/8$ under $A$ and $x_i=t_i^2/8+(t_{-i}-\tfrac12)$ under $B$, show that both are Bayesian incentive compatible with lowest-type utility $0$, compare the receipts at the profile $(0,0)$, and compute both expected revenues. What happens to $B$'s revenue with the payments $t_i^2/8-1$ instead? Which library theorem does **not** apply here, and why does Theorem 7.1 suffice? (b) Values in $\{1,2\}$ with $\Pr(1,1)=\Pr(2,2)=0.4$ and $\Pr(1,2)=\Pr(2,1)=0.1$; the higher report wins and equal reports split the item; reports are truthful. Compute bidder 1's win probability at value $2$ with the conditional law and with the marginal law.

**Solution.** (a) *Feasibility:* under $A$ each $p_i\in[\tfrac14,\tfrac12]$ and $\sum_ip_i\le1$; under $B$ each $p_i\in[\tfrac18,\tfrac58]$ and $\sum_ip_i=\tfrac34$. *Cancellation:* the tilt $\tfrac{1/2-\bar t_{-i}}4$ has mean $0$ under the rival's uniform law, so integrating out the rival gives $Q_i(s)=\tfrac14+\tfrac s4$ on $[0,1]$ under both rules, although at $(0,0)$ bidder 1 wins with probability $\tfrac14$ under $A$ and $\tfrac38$ under $B$. *Payments:* Lesson 6 gives $P_i(s)=sQ_i(s)-\int_0^sQ_i=\tfrac{s^2}8$ when $U_i(0)=0$. Under $A$ the interim payment is $\tfrac{s^2}8$; under $B$ the added term $t_{-i}-\tfrac12$ also has mean $0$, so the interim payment is again $\tfrac{s^2}8$. Both are incentive compatible with lowest-type utility $0$. *Receipts:* at $(0,0)$ the seller collects $0$ under $A$ and $-1$ under $B$. *Revenue:* $2\,\mathbb{E}[t^2/8]=\tfrac1{12}$ for both. *Boundary:* with payments $t_i^2/8-1$, rule $B$ keeps the same interim allocation and incentive compatibility but gives each lowest type utility $1$, and revenue falls to $\tfrac1{12}-2$; a common lowest-type utility cannot be dropped. [`SingleParameter.integral_sum_payment_eq_of_truthfulUtility_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-sum-payment-eq-of-truthful-util.md) assumes one common ex-post allocation rule, which $A$ and $B$ do not share; Theorem 7.1 uses only the interim allocations, through the payment formula and Fubini. (b) Conditional: $\Pr[t_2=1\mid t_1=2]=0.2$, so the win probability is $0.2\cdot1+0.8\cdot\tfrac12=0.6$. Marginal: $0.5\cdot1+0.5\cdot\tfrac12=0.75$. With correlation the interim allocation must use the conditional law.

**Checked in Lean:** In this directory, [(b) 3/5 and 3/4](FiniteExpectations.lean#L29). In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [(a) the rules differ](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L162); [(a) equal interim allocations](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L187); [(a) receipts at (0,0)](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L205); [(a) revenue 1/12](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L312); [(a) the subsidy variant](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/InterimRevenueEquivalence.lean#L385).

## Problem set 8: bid shading

[Back to Lesson 8](single-parameter.md#lesson-8-order-statistics-and-bid-shading)

### Exercise 8.1. The win probability of an arbitrary bid

*Basic.* $n=3$ bidders, values uniform on $[0,1]$, opponents bidding $\beta(t)=\tfrac23t$ in a first-price auction. For a bidder of value $t=0.6$, compute the win probability and utility of every bid $b\ge0$, and find the best bid.

**Solution.** Opponents' bids lie in $[0,\tfrac23]$. For $b\le\tfrac23$ the win probability is $(\tfrac32b)^2$ and utility $(0.6-b)\tfrac94b^2$, maximized at $b=\tfrac23\cdot0.6=0.4$ with utility $0.2\cdot0.36=0.072=t^3/3$. For $b>\tfrac23$ the bidder wins surely and gets $0.6-b<0$. The bid $0$ wins with probability $0$. The best bid is $0.4$.

**Checked in Lean:** In this directory, [win probability up to 2/3](FormatExercises.lean#L60); [above 2/3](FormatExercises.lean#L73); [expected utility](FormatExercises.lean#L98); [overbidding](FormatExercises.lean#L107); [the zero bid](FormatExercises.lean#L121); [the best bid](FormatExercises.lean#L132).

### Exercise 8.2. A losing all-pay bid and a losing first-price bid

*Synthesis.* With two uniform bidders and the equilibria of Theorems 8.1 and 8.2, compare what a bidder of value $\tfrac14$ who loses to a bidder of value $1$ pays in each format, and what it would have paid by bidding its value.

**Solution.** First price: it bids $\tfrac18$, loses and pays $0$. All pay: it bids $\tfrac1{32}$, loses and pays $\tfrac1{32}$. Bidding its value $\tfrac14$ would lose in both formats (the opponent bids $\tfrac12$ in each); it would pay $0$ in the first-price auction and $\tfrac14$ in the all-pay auction, a realized utility of $-\tfrac14$. Truthful bidding is safe after losing in a first-price auction and costly in an all-pay auction.

**Checked in Lean:** In this directory, [equilibrium bids and value bids in both formats](FormatExercises.lean#L519). In the library at revision `ed29dbe` of `main`, merged after the revision these pages otherwise pin, [first-price loser](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L136); [all-pay loser](https://github.com/facebookresearch/atlas-lean/blob/ed29dbebfd9a72134bbe052665848f6a5653e7cb/MathlibExtTest/GameTheory/MechanismDesign/AuctionFormats.lean#L140).

### Exercise 8.3. Boundary: zero, ties and out-of-range bids

For the equilibria of Theorems 8.1 and 8.2, explain why (a) the bid $0$, (b) ties between bids and (c) bids above $\tfrac{n-1}n$ need no separate equilibrium analysis beyond what the proofs did, and why (d) negative bids are excluded by the legal bid space rather than by an optimality argument.

**Solution.** (a) Against strictly increasing, atomless opponent bids, $0$ wins with probability $0$, utility $0\le t^n/n$ in either format (in the all-pay auction it also costs $0$). (b) Opponents' bids are atomless when $n\ge2$, so any given bid ties with probability $0$; the tie rule changes no expectation. Distributional ties are null here, not impossible. (c) Such a bid wins surely and costs more than $\tfrac{n-1}n$, which also wins surely; the proofs showed $\tfrac{n-1}n$ is no better than the equilibrium bid. (d) The model allows nonnegative bids only; in an all-pay auction a negative bid would be a payment *from* the seller, which the format forbids.

**Checked in Lean:** In this directory, [(a)](FormatExercises.lean#L159); [(b) null ties](FormatExercises.lean#L182); [(b) a realized tie](FormatExercises.lean#L189); [(c)](FormatExercises.lean#L204); [(d)](FormatExercises.lean#L219).

## Problem set 9: regular optimal auctions

[Back to Lesson 9](revenue.md#lesson-9-regular-optimal-auctions)

### Exercise 9.1. Virtual values of uniform laws

*Basic.* Compute $\varphi$ for the uniform law on $[a,b]$ and check regularity. What is the optimal reserve for two i.i.d. bidders uniform on $[0,1]$, and the optimal revenue?

**Solution.** $F(t)=\tfrac{t-a}{b-a}$, $f=\tfrac1{b-a}$, so $\varphi(t)=t-(b-t)=2t-b$, strictly increasing; the library's tests compute $2t-100$ on $[0,100]$ ([VirtualValuation tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualValuation.lean#L25)). For $[0,1]$: reserve $\tfrac12$. The optimal revenue is $\mathbb{E}[(2M-1)^+]$ with $M=\max(t_1,t_2)$ of density $2m$: $\int_{1/2}^1(2m-1)2m\,dm=\tfrac5{12}$.

**Checked in Lean:** In this directory, [every uniform law](WorkedDetails.lean#L91); [the reserve 1/2 and the optimum 5/12](WorkedDetails.lean#L99).

### Exercise 9.2. Two heterogeneous bidders

*Synthesis.* Bidder 1 is uniform on $[0,1]$ and bidder 2 uniform on $[0,2]$. (a) Find the optimal winner and payment at $(0.8,1.2)$ and at $(0.3,1.2)$, and compare with Vickrey. (b) Compute the optimal expected revenue. (c) Prove that the optimal mechanism's allocation and payments are measurable and its payment slices integrable.

**Solution.** (a) $\varphi_1=2t-1$, $\varphi_2=2t-2$. At $(0.8,1.2)$: $(0.6,0.4)$, so bidder 1 wins although it bid less. It wins exactly when $\varphi_1(s)\ge0.4$ (it has the smaller index, so it wins the tie), that is for $s\ge0.7$, and pays this critical value, $0.7$, which is attained: at the report $0.7$ the virtual values tie at $0.4$ and bidder 1 wins. Vickrey would sell to bidder 2 at $0.8$. At $(0.3,1.2)$: $(-0.4,0.4)$; bidder 2 wins exactly when $\varphi_2(s)>0$, that is for $s>1$. At the report $1$ nobody wins, so the set of winning reports has no least element; bidder 2 pays the infimum of its winning reports, $1$, which is not attained. Vickrey would charge $0.3$. (b) $\varphi_1^+$ has distribution function $\tfrac{1+x}2$ on $[0,1]$, $\varphi_2^+$ has $\tfrac{x+2}4$ on $[0,2]$, so $\mathbb{E}[\max(\varphi_1^+,\varphi_2^+)]=\int_0^1\big(1-\tfrac{(1+x)(x+2)}8\big)dx+\int_1^2\tfrac{2-x}4dx=\tfrac{25}{48}+\tfrac6{48}=\tfrac{31}{48}$. (c) The allocation is a finite Boolean combination of the sets $\{\varphi_i(t_i)>0\}$, $\{\varphi_i(t_i)>\varphi_j(t_j)\}$ and $\{\varphi_i(t_i)=\varphi_j(t_j)\}$, measurable because each $\varphi_i$ is continuous. The critical value is $g_i(m_i(t_{-i}))$ where $m_i$ is a maximum of finitely many continuous functions and $g_i(m)=\inf\{s:\varphi_i(s)>m\}$ (or $\ge$, by the tie rule) is monotone, hence Borel. Payments lie in $[0,h_i]$, so every slice is bounded and integrable.

**Checked in Lean:** In this directory, [(a) at (0.8, 1.2): winner and payment 0.7](Heterogeneous.lean#L453); [(a) bidder 1 wins exactly when it reports at least 0.7](Heterogeneous.lean#L1117); [(a) at the tie (0.7, 1.2) bidder 1 wins](Heterogeneous.lean#L1125); [(a) 0.7 is the least winning report, attained, and equals the payment](Heterogeneous.lean#L1134); [(a) at (0.3, 1.2): winner and payment 1](Heterogeneous.lean#L490); [(a) bidder 2 wins exactly when it reports more than 1](Heterogeneous.lean#L1146); [(a) at (0.3, 1) nobody wins](Heterogeneous.lean#L1154); [(a) 1 is the infimum of the winning reports, not attained, and equals the payment](Heterogeneous.lean#L1164); [(b) revenue 31/48](Heterogeneous.lean#L344); [(b) 31/48 is the greatest revenue over the benchmark class](Heterogeneous.lean#L531); [(c) measurability and slice integrability](Heterogeneous.lean#L539).

### Exercise 9.3. Boundary: negative scores, flat scores and capacity

(a) At $(0.2,0.4)$ with two uniform bidders on $[0,1]$, what does the optimal auction do? (b) Explain how the tie rule of Lesson 9 handles a flat stretch of $\varphi_i$, and what goes wrong if raw bids break the tie. (c) Show that the identity of Lesson 9, Step 1, applied to $p=(\mathbf 1[\varphi_1>0],\mathbf 1[\varphi_2>0])$, "predicts" revenue $\tfrac12>\tfrac5{12}$, and explain the error.

**Solution.** (a) Virtual values $(-0.6,-0.2)$: no sale. (b) On a flat stretch the score vector does not change with $t_i$, so a rule reading scores gives the same allocation; [`monotone_allocation_of_monotone_virtualValue`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/VirtualSurplus.lean#L85). A rule that uses raw bids to break the tie can allocate at the lower bid and not at the higher one, which no payment can support: [`exists_decreasing_allocation_of_flat_virtualValue`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/VirtualSurplus.lean#L100), and the library's tests check both a score-based selector that stays monotone on a flat piece of the score ([VirtualSurplus tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualSurplus.lean#L80)) and a raw-report chooser that is optimal at every report but not monotone ([VirtualSurplus tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualSurplus.lean#L90)). (c) Each coordinate lies in $[0,1]$, so the identity ([`SingleParameter.integral_sum_payment_eq`](../../../blueprint/roadmap/GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/integral-sum-payment-eq.md)) holds and gives $2\,\mathbb{E}[(2t-1)^+]=\tfrac12$. But $p$ gives the item to both bidders when both virtual values are positive, which violates $\sum_ip_i\le1$. The bound $\tfrac5{12}$ is for feasible single-item mechanisms only.

**Checked in Lean:** In this directory, [(a)](WorkedDetails.lean#L114); [(c)](WorkedDetails.lean#L137). In the library's tests, [(b) a score rule on a flat piece](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualSurplus.lean#L80); [(b) a raw-report rule](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/VirtualSurplus.lean#L90).

## Problem set 10: ironing

[Back to Lesson 10](revenue.md#lesson-10-irregularity-and-ironing)

### Exercise 10.1. Knots and slopes of a three-point prior

*Basic.* Values $(1,2,8)$ with masses $\tfrac13$ each. Compute the tail quantiles, revenue knots, raw slopes, the least concave majorant and the ironed values. What is the optimal one-bidder revenue?

**Solution.** Quantiles $(1,\tfrac23,\tfrac13,0)$; knots $R=(1,\tfrac43,\tfrac83,0)$. Raw slopes, value $8$ first: $\tfrac{8/3-0}{1/3}=8$, $\tfrac{4/3-8/3}{1/3}=-4$, $\tfrac{1-4/3}{1/3}=-1$. The majorant replaces the segment through $(\tfrac23,\tfrac43)$ by the chord from $(\tfrac13,\tfrac83)$ to $(1,1)$, slope $-\tfrac52$, height $\tfrac{11}6$ at $\tfrac23$. Ironed values: $(-\tfrac52,-\tfrac52,8)$ for $(1,2,8)$, which are nondecreasing. These are the objects of [`SingleParameter.FiniteValuePrior.AreIronedVirtualValues`](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExt/GameTheory/MechanismDesign/IronedVirtualValuation.lean#L200). One bidder: posting $8$ earns $\tfrac83$, more than posting $2$ ($\tfrac43$) or $1$ ($1$). For comparison, the library's tests certify another nonconcave three-point prior, values $(1,3,10)$ with masses $(\tfrac12,\tfrac14,\tfrac14)$: knots $1,\tfrac32,\tfrac52,0$, raw slopes $-1,-4,10$, and ironed values $(-2,-2,10)$ from the chord of slope $-2$ between $(\tfrac14,\tfrac52)$ and $(1,1)$ ([IronedVirtualValuation tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/IronedVirtualValuationTests.lean#L522)).

**Checked in Lean:** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [raw slopes](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L69); [the majorant](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L119); [ironed values](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L182); [the optimum 8/3](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L230).

### Exercise 10.2. The ironing inequality by summation by parts

*Synthesis.* Prove Theorem 10.1 for a finite prior and check equality for the one-bidder optimum of Exercise 10.1.

**Solution.** See the finite-case proof in Lesson 10: $\sum_j(q_j-q_{j+1})(\bar\varphi_j-\varphi_j)x_j=\sum_j(C_j-R_j)(x_j-x_{j-1})\ge0$. In Exercise 10.1 only $j=2$ (value $2$) has $C_j>R_j$. The allocation "sell only to value $8$" is $x=(0,0,1)$, so $x_2-x_1=0$ and equality holds: $\sum_j\tfrac13\bar\varphi_jx_j=\tfrac83$, the revenue of price $8$. The allocation "sell to values $2$ and $8$" has $x_2-x_1=1$ and loses $(C_2-R_2)\cdot1=\tfrac{11}6-\tfrac43=\tfrac12$ relative to its ironed surplus; its revenue is $\tfrac43$.

**Checked in Lean:** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [the inequality](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/FiniteIroning.lean#L762); [equality](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/FiniteIroning.lean#L777); [the summation by parts at (0,1,1)](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L275).

### Exercise 10.3. Boundary: raw virtual ranking is not monotone

(a) One buyer with the prior of Exercise 10.1. Serve exactly the types whose raw virtual value exceeds $-2$. Show that the allocation is not monotone, so that no payment rule makes it truthful, and that the same cutoff applied to the ironed values gives a monotone rule. (b) Two bidders i.i.d. from that prior, and a rule that must always sell to the bidder whose **reported** value has the highest raw virtual value, ties to bidder 2. Show that bidder 1's allocation is not monotone, and that ironed values repair it.

**Solution.** (a) The raw values by increasing value are $(-1,-4,8)$, so the rule serves values $1$ and $8$ and not $2$: the allocation is $(1,0,1)$. Raising the value from $1$ to $2$ lowers the allocation, and Lesson 6 shows that no payments make such a rule truthful. The ironed values are $(-\tfrac52,-\tfrac52,8)$, so the same cutoff serves only value $8$: the allocation $(0,0,1)$ is monotone and is the optimal price $8$ of Exercise 10.1. (b) Bidder 2 at value $2$ has raw score $-4$. Bidder 1 at value $1$ has score $-1>-4$ and wins; at value $2$ its score is $-4$, a tie, and it loses. Raising the value lowers the allocation, so no payments make the rule truthful (a library test shows that the decreasing allocation $1-t$ cannot be implemented, [SingleParameter tests](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SingleParameter.lean#L33)). With ironed values both values $1$ and $2$ score $-\tfrac52$: bidder 1 ties at both, loses at both, and the allocation is monotone.

**Checked in Lean:** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [(a)](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L209). In pull requests not merged at the snapshot, [(b) value 1 wins](https://github.com/facebookresearch/atlas-lean/blob/594d77f8e4274c6a7ddac36af25aec5ae32657e8/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L513); [(b) value 2 loses](https://github.com/facebookresearch/atlas-lean/blob/594d77f8e4274c6a7ddac36af25aec5ae32657e8/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L518); [(b) no truthful payments](https://github.com/facebookresearch/atlas-lean/blob/594d77f8e4274c6a7ddac36af25aec5ae32657e8/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L543); [(b) ironed scores are monotone](https://github.com/facebookresearch/atlas-lean/blob/594d77f8e4274c6a7ddac36af25aec5ae32657e8/MathlibExtTest/GameTheory/MechanismDesign/FiniteIroning.lean#L523).

## Problem set 11: competition

[Back to Lesson 11](revenue.md#lesson-11-competition-versus-optimization)

### Exercise 11.1. Uniform values in expectation and at one profile

*Basic.* Values uniform on $[0,1]$, $n=2$. Compute both sides of Theorem 11.1, and both auctions' receipts at the profile $(0.8,0.1)$ with third value $0.2$.

**Solution.** Left side: the second-highest of three uniforms is $\mathrm{Beta}(2,2)$, mean $\tfrac12$. Right side: $\tfrac5{12}$ (Exercise 9.1). At the profile, the reserve auction sells to $0.8$ at $\max(0.5,0.1)=0.5$; Vickrey on three bidders sells to $0.8$ at $0.2$. The inequality $\tfrac12\ge\tfrac5{12}$ holds in expectation and fails at this profile.

**Checked in Lean:** In this directory, [the optimum 5/12](Capstone.lean#L40); [the three-bidder receipt 1/2](Capstone.lean#L25); [the profile](CapstoneDerivations.lean#L105).

### Exercise 11.2. The fallback auction earns the optimal $n$-bidder revenue

*Synthesis.* Prove step 1 of Theorem 11.1 without using any optimality.

**Solution.** Bidders $1,\dots,n$ face $\mathrm{OPT}_n$ exactly, since its allocation and payments ignore bidder $n+1$; bidder $n+1$ pays nothing. So at every profile $(v_1,\dots,v_{n+1})$ the total payment of the fallback auction is $\mathrm{Rev}(\mathrm{OPT}_n)(v_1,\dots,v_n)$. Integrating a function of the first $n$ coordinates against the $(n+1)$-fold product gives its integral against the $n$-fold product, because the extra factor is a probability measure. Hence the expected revenues agree, on their two different probability spaces.

**Checked in Lean:** In pull requests not merged at the snapshot, [pointwise payments](https://github.com/facebookresearch/atlas-lean/blob/249ff28ff6c4bfee869f5a28cecb8cc980e18a64/MathlibExt/GameTheory/MechanismDesign/BulowKlemperer.lean#L256); [the marginal law](https://github.com/facebookresearch/atlas-lean/blob/249ff28ff6c4bfee869f5a28cecb8cc980e18a64/MathlibExt/GameTheory/MechanismDesign/BulowKlemperer.lean#L294); [expected revenue](https://github.com/facebookresearch/atlas-lean/blob/249ff28ff6c4bfee869f5a28cecb8cc980e18a64/MathlibExt/GameTheory/MechanismDesign/BulowKlemperer.lean#L325).

### Exercise 11.3. Boundary: distinct priors are not interchangeable

Show that Theorem 11.1 fails if the extra bidder's value has a different law, with $n=1$: (a) the extra value is uniform on $[0,\tfrac1{10}]$; (b) it is identically $0$.

**Solution.** $\mathrm{OPT}_1=\tfrac14$. (a) Vickrey earns $\mathbb{E}[\min(v_1,v_2)]=\int_0^{1/10}(1-s)(1-10s)\,ds=\tfrac{29}{600}<\tfrac14$. (b) Vickrey earns $0$. Step 3 of the proof needs a **common** virtual value function, so that the highest value has the highest virtual value; with different laws it fails.

**Checked in Lean:** In this directory, [the optimum 1/4](Heterogeneous.lean#L787); [(a) 29/600](Heterogeneous.lean#L814); [(b) 0](Heterogeneous.lean#L861); [all three together](Heterogeneous.lean#L880).

## Problem set 12: cyclic monotonicity

[Back to Lesson 12](multidimensional.md#lesson-12-cyclic-monotonicity-and-payments)

### Exercise 12.1. Summing deviations around a cycle

*Basic.* For the lottery rule of Lesson 12 (types $(0,t)$, $t=0,1,2$; probabilities $0,\tfrac12,1$), check cyclic monotonicity on every cycle through all three types, and prove the necessity direction of Theorem 12.1 in general.

**Solution.** $\ell(w\to v)=t_v(q_v-q_w)$. Cycle $0\to1\to2\to0$: $\tfrac12+2\cdot\tfrac12+0\cdot(0-1)=\tfrac32\ge0$. Cycle $0\to2\to1\to0$: $2+1\cdot(-\tfrac12)+0=\tfrac32\ge0$. Two-cycles: $\ell(0\to1)+\ell(1\to0)=\tfrac12$, $\ell(1\to2)+\ell(2\to1)=1-\tfrac12=\tfrac12$, $\ell(0\to2)+\ell(2\to0)=2$. Necessity: summing $p(v^{j+1})\le p(v^j)+\ell(v^j\to v^{j+1})$ around a cycle telescopes the payments.

**Checked in Lean:** In this directory, [the five cycle totals](FiniteExpectations.lean#L45). In pull requests not merged at the snapshot, [the necessity argument](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L25).

### Exercise 12.2. Prices from anchored path lengths

*Synthesis.* (a) Construct the potential prices for the lottery rule, anchored at type $0$, and verify incentive compatibility. (b) Types are the natural numbers. The utility of type $v$ for the outcome assigned to report $w$ is $u(v,w)=-s(w,v)$, where $s(w,w)=0$, $s(0,v)=1/v$ for $v\ge2$, $s(w,1)=0$ for $w\ge2$, and $s(w,v)=1$ otherwise. Show that the rule is cyclically monotone, that the price of type $1$ anchored at $p(0)=0$ is $0$, that no finite walk from $0$ to $1$ attains it, and that the constructed prices still implement the rule. (c) An illustration with a continuum of types: on $D=(0,1]$ with $f(v)=v$ (one good, allocation probability $v$), anchored at $v^0=1$, show that the infimum defining $p(\tfrac12)$ is $-\tfrac38$, is not attained by any finite path, and is bounded below as Lesson 12 claims.

**Solution.** (a) $p(0)=0$, $p(1)=\min(\tfrac12,\,2-\tfrac12)=\tfrac12$, $p(2)=\min(2,\,\tfrac12+1)=\tfrac32$. Type $2$: own lottery $2-\tfrac32=\tfrac12$, type $1$'s $1-\tfrac12=\tfrac12$, type $0$'s $0$. Type $1$: $\tfrac12-\tfrac12=0$, versus $1-\tfrac32=-\tfrac12$ and $0$. Type $0$ values every lottery at $0$, so its utilities from reporting $0,1,2$ are $0,-\tfrac12,-\tfrac32$, and truthful reporting is optimal. All of these are net utilities, value minus price. (b) The length of the step $w\to v$ is $u(v,v)-u(v,w)=s(w,v)\ge0$, so every cycle has nonnegative length and the rule is cyclically monotone. The walk $0\to n\to1$ with $n\ge2$ has length $\tfrac1n+0$, so the infimum over walks from $0$ to $1$ is at most $0$. Every walk from $0$ to $1$ must leave $0$, and its first step away from $0$ costs $s(0,v)>0$ ($1/v$ or $1$), while no step costs less than $0$; so every walk has positive length and the infimum $0$ is not attained. The prices are still a potential, $p(v)\le p(w)+s(w,v)$, by the argument of Lesson 12, which never uses a shortest walk; that inequality is incentive compatibility. (c) $\ell(w\to v)=v(v-w)$, and $v(v-w)-\tfrac{v^2-w^2}2=\tfrac{(v-w)^2}2\ge0$. Summing along any path from $1$ to $\tfrac12$, its length is at least $\tfrac{(1/2)^2-1^2}2=-\tfrac38$, with equality only if every step has length zero, which is impossible since the endpoints differ. Monotone paths with $N$ equal steps have length $-\tfrac38+\tfrac1{8N}$, so the infimum is $-\tfrac38$. The return edge bounds it below as in the proof, $-\ell(\tfrac12\to1)=-\tfrac12\le-\tfrac38$, and the direct edge bounds it above, $\ell(1\to\tfrac12)=\tfrac12(\tfrac12-1)=-\tfrac14$. The resulting price difference $p(\tfrac12)-p(1)=-\tfrac38$ matches the single-parameter payment $P(v)=v^2/2$ of Lesson 6.

**Checked in Lean:** In this directory, [(c) no attaining walk](ContinuousRochetExercise.lean#L121); [(c) the mesh](ContinuousRochetExercise.lean#L169); [(c) the price -3/8](ContinuousRochetExercise.lean#L194); [(c) the edge bounds](ContinuousRochetExercise.lean#L212). In pull requests not merged at the snapshot, [(a) price 1/2](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L291); [(a) price 3/2](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L306); [(b) price 0](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L379); [(b) no attaining walk](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L413); [(b) the prices implement](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L405).

### Exercise 12.3. Boundary: pairwise monotone but not cyclically monotone

Three types over three outcomes; type $t$ values outcome $t$ at $1$, outcome $t-1$ (mod $3$) at $2$, outcome $t+1$ at $0$; the rule gives each type its own outcome. Show that weak monotonicity holds for every pair and that no payments exist. What happens on an empty or a singleton domain, and with a cycle that repeats a type?

**Solution.** For types $s\ne t$, weak monotonicity requires $v_s(o_t)-v_s(o_s)\le v_t(o_t)-v_t(o_s)$, where $o_t$ is type $t$'s outcome: in every pair the two sides are equal (for types $0$ and $1$ both are $-1$), so the inequality holds with equality; [`SocialChoiceMonotonicity.IsWeaklyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-weakly-monotone.md). The cycle $0\to1\to2\to0$ has gains $(1-2)+(1-2)+(1-2)=-3<0$, violating [`SocialChoiceMonotonicity.IsCyclicallyMonotone`](../../../blueprint/roadmap/GameTheory/mechanism-design/dsic-characterizations/is-cyclically-monotone.md), so by Theorem 12.1 no payments exist. These are the library's test examples ([weak monotonicity](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SocialChoiceMonotonicityTests.lean#L53), [failed cycle](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SocialChoiceMonotonicityTests.lean#L69)). Empty domain: nothing to check. Singleton: every step of a cycle goes from the one type to itself and has length $0$, so every cycle has total length $0$, whatever its number of steps, and any constant price implements the rule. Repeated types: a step from a type to itself always has length $0$ (other steps can have length $0$ too, for instance between two types that receive the same lottery). A cycle that leaves a type and comes back adds the whole length of that subcycle, which need not be $0$. For the lottery rule of Exercise 12.1, $0\to1\to0$ has length $\tfrac12$, inserting a step that stays put, $0\to0\to1\to0$, keeps $\tfrac12$, and $0\to1\to0\to1\to0$ has length $1$. Because every closed walk splits into simple cycles whose lengths add, the failing simple cycle $0\to1\to2\to0$ is the one that matters here.

**Checked in Lean:** In this directory, [a stationary step and a repeated two-cycle](FiniteExpectations.lean#L54). In the library's tests, [weak monotonicity](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SocialChoiceMonotonicityTests.lean#L53); [the failed cycle](https://github.com/facebookresearch/atlas-lean/blob/c0bc7bac03a9c919dfb96f0fa473ed872171b95e/MathlibExtTest/GameTheory/MechanismDesign/SocialChoiceMonotonicityTests.lean#L69). In pull requests not merged at the snapshot, [empty domain](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L70); [singleton domain](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L75); [a repeated cycle](https://github.com/facebookresearch/atlas-lean/blob/da1a7d3fc6f227ace4aae34c2873488ff826912c/MathlibExtTest/GameTheory/MechanismDesign/RochetLotteryTests.lean#L42).

## Problem set 13: simple mechanisms

[Back to Lesson 13](revenue.md#lesson-13-simple-mechanisms-versus-the-optimum)

### Exercise 13.1. Tracing fixed-order offers

*Basic.* Bidders 1, 2, 3 have values uniform on $[0,1]$, $[0,2]$, $[0,1]$. (a) Compute $t=\tfrac12\mathbb{E}[\max_i\varphi_i^+]$ and the three prices of Theorem 13.1. (b) Trace the offers at the profile $(0.6,1.3,0.9)$. (c) Compare with the optimal auction's winner and with the highest raw bid. (d) Compute the expected revenue of the offers and of the optimum.

**Solution.** (a) $\mathbb{E}[\max_i\varphi_i^+]=\tfrac{143}{192}$, so $t=\tfrac{143}{384}$. Prices: $\tfrac{t+1}2=\tfrac{527}{768}\approx0.686$ for bidders 1 and 3, $\tfrac{t+2}2=\tfrac{911}{768}\approx1.186$ for bidder 2. (b) Bidder 1 declines ($0.6<0.686$); bidder 2 accepts at $1.186$. (c) Virtual values $(0.2,0.6,0.8)$: the optimal auction sells to bidder 3, which must beat $0.6$ strictly to win the tie against the smaller index. It wins for every value above $0.8$ and not at $0.8$, so it pays the infimum of its winning values, the critical value $0.8$. The highest raw bid is bidder 2's; Vickrey would sell to it at $0.9$. (d) The offers earn $\tfrac{241}{768}\cdot\tfrac{527}{768}+\tfrac{527}{768}\cdot\tfrac{625}{1536}\cdot\tfrac{911}{768}+\tfrac{527}{768}\cdot\tfrac{911}{1536}\cdot\tfrac{241}{768}\cdot\tfrac{527}{768}=\tfrac{441245793215}{695784701952}\approx0.634$; the optimum is $\tfrac{143}{192}\approx0.745$, so the ratio is about $0.85\ge\tfrac12$.

**Checked in Lean:** In this directory, [(a) the threshold](Heterogeneous.lean#L927); [(a) the prices](Heterogeneous.lean#L934); [(a) each price is the least value reaching the threshold](Heterogeneous.lean#L939); [(b) the trace, with the library's posted-price mechanism](Heterogeneous.lean#L959); [(c) the optimal auction at the profile](Heterogeneous.lean#L1020); [(c) the allocation on bidder 3's slice](Heterogeneous.lean#L1190); [(c) bidder 3 wins exactly when its value exceeds 0.8](Heterogeneous.lean#L1211); [(c) at 0.8 the tie goes to bidder 2](Heterogeneous.lean#L1228); [(c) 0.8 is the infimum of bidder 3's winning values, not attained, and equals its payment](Heterogeneous.lean#L1249); [(d) the offers' revenue](Heterogeneous.lean#L992); [(d) the optimum 143/192](Heterogeneous.lean#L901).

### Exercise 13.2. The half-revenue guarantee with exact ties

*Synthesis.* Prove Theorem 13.1, citing exactly which hypothesis of [`ProbabilityTheory.single_threshold_prophet_inequality`](../../../blueprint/roadmap/Probability/martingales/prophet-inequalities/prophet-inequality-with-a-single-threshold.md) each step verifies.

**Solution.** Setting: $n\ge1$ bidders, values on $[0,h_i]$ with $h_i>0$, and the probability space is the product of the value laws, each of mass $1$ because each density integrates to $1$, so the product is a probability measure. If $t=0$, every $\varphi_i\le0$ almost surely and the optimal revenue is $0$, so there is nothing to prove; assume $t>0$. Measurability: $X_i=\varphi_i(v_i)^+$ is a continuous function of $v_i$. Independence: functions of independent values. Integrability and nonnegativity: $\varphi_i(v)=v-\frac{1-F_i(v)}{f_i(v)}\le v\le h_i$, so $0\le X_i\le h_i$. Accept set: with $p_i=\min\{v\in[0,h_i]:\varphi_i(v)\ge t\}$ (a minimum, attained because $\varphi_i$ is continuous) and acceptance at indifference, bidder $i$, if it is reached, accepts iff $X_i\in[t,\infty)$, a measurable set between $(t,\infty)$ and $[t,\infty)$; it buys iff it accepts and every earlier bidder declined, which is exactly the threshold rule's choice (Exercise 13.1's trace shows a bidder who would accept but is not reached). If $\varphi_i<t$ on all of $[0,h_i]$, the minimum does not exist and bidder $i$ is never offered the item; since $t>0$ this agrees with $X_i<t$ for every value, so the acceptance set is still $[t,\infty)$. Revenue: each bidder faces a price independent of its own value, so Lesson 9's identity gives revenue $=\mathbb{E}[\sum_i\varphi_i(v_i)x_i]$, and on the event that $i$ buys, $\varphi_i(v_i)\ge t>0$ equals $X_i$. So revenue equals the threshold rule's reward, which is at least $t$; and $2t$ is the optimal revenue.

**Checked in Lean:** In pull requests not merged at the snapshot, [Theorem 13.1](https://github.com/facebookresearch/atlas-lean/blob/02cd6570f3aa2af05a2f3fd9c2b15b79bcede31a/MathlibExt/GameTheory/MechanismDesign/SequentialPostedPriceProphet.lean#L584); [the mechanism's properties](https://github.com/facebookresearch/atlas-lean/blob/02cd6570f3aa2af05a2f3fd9c2b15b79bcede31a/MathlibExt/GameTheory/MechanismDesign/SequentialPostedPriceProphet.lean#L599).

### Exercise 13.3. Boundary: a welfare guarantee without a revenue guarantee

One bidder with value $1$ with probability $0.9$ and $100$ with probability $0.1$. Compute the welfare-prophet price $\tfrac12\mathbb{E}[v]$, its welfare and revenue, and the optimal revenue.

**Solution.** $\mathbb{E}[v]=10.9$, price $5.45$. The bidder buys only at value $100$: welfare $0.1\cdot100=10\ge5.45$, revenue $0.1\cdot5.45=0.545$. Posting $100$, with the sale at equality, earns $10$, and no truthful, individually rational mechanism earns more: with allocation probabilities $x_L,x_H$ and payments $p_L,p_H$, the high type's constraint against reporting low gives $p_H\le100(x_H-x_L)+p_L$, and the low type's participation gives $p_L\le x_L$, so revenue $0.9p_L+0.1p_H\le p_L+10x_H-10x_L\le10x_H-9x_L\le10$. The welfare guarantee holds and revenue is about $5\%$ of the optimum. The law is atomic, outside the continuous-density hypotheses of Theorem 13.1; it is not irregular (its discrete revenue curve, with knots $(0,0)$, $(0.1,10)$, $(1,1)$, has slopes $100$ and $-10$ and is concave). The example only shows that the welfare statement does not transfer to revenue.

**Checked in Lean:** In this directory, [price, welfare and revenue](WelfareAndRevenue.lean#L41); [the optimum 10](WelfareAndRevenue.lean#L62); [the revenue curve's slopes](WelfareAndRevenue.lean#L80). In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [the general finite statement: an optimal posted price earns at least as much as every feasible, incentive-compatible, individually rational mechanism](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/FiniteMonopolyRevenue.lean#L301).

## Problem set 14: two goods

[Back to Lesson 14](multidimensional.md#lesson-14-revenue-with-two-goods)

### Exercise 14.1. The nine types of the lottery example

*Basic.* For the Hart–Reny prior of Lesson 14 and the menu $A=(\tfrac12,0)$ at $1$, $B=(0,\tfrac12)$ at $1$, $C=(1,1)$ at $4$, tabulate every type's mass and utility for each option, its seller-favorable choice, and the revenue.

**Solution.**

| Type | Mass | Opt out | $A$ | $B$ | $C$ | Choice |
| --- | --- | --- | --- | --- | --- | --- |
| $(1,1)$ | $1/36$ | $0$ | $-1/2$ | $-1/2$ | $-2$ | opt out |
| $(1,2)$ | $1/12$ | $0$ | $-1/2$ | $0$ | $-1$ | $B$ (tie) |
| $(1,4)$ | $1/18$ | $0$ | $-1/2$ | $1$ | $1$ | $C$ (tie) |
| $(2,1)$ | $1/12$ | $0$ | $0$ | $-1/2$ | $-1$ | $A$ (tie) |
| $(2,2)$ | $1/4$ | $0$ | $0$ | $0$ | $0$ | $C$ (tie) |
| $(2,4)$ | $1/6$ | $0$ | $0$ | $1$ | $2$ | $C$ |
| $(4,1)$ | $1/18$ | $0$ | $1$ | $-1/2$ | $1$ | $C$ (tie) |
| $(4,2)$ | $1/6$ | $0$ | $1$ | $0$ | $2$ | $C$ |
| $(4,4)$ | $1/9$ | $0$ | $1$ | $1$ | $4$ | $C$ |

Revenue: $\tfrac1{12}+\tfrac1{12}$ from $A$ and $B$, plus $4\cdot\tfrac{29}{36}$ from $C$: $\tfrac16+\tfrac{29}9=\tfrac{61}{18}$. Each row's choice is a maximum of its row, so the menu is incentive compatible and individually rational; the ties are why the seller-favorable convention is part of the claim.

*Dual certificate for the bound $\tfrac{61}{18}$.* Write $q_j(t)$ for type $t$'s probability of good $j$, and "$t\not\to s$" for the constraint that type $t$ does not gain by reporting $s$. Add the participation constraints of types $(1,1)$ and $(2,1)$ with weights $\tfrac34$ and $\tfrac14$, and these incentive constraints with the listed weights: $(1,2)\not\to(1,1)$: $\tfrac14$; $(1,4)\not\to(1,2)$: $\tfrac1{12}$; $(2,2)\not\to(1,1)$: $\tfrac{17}{36}$; $(2,2)\not\to(1,2)$: $\tfrac1{12}$; $(2,2)\not\to(2,1)$: $\tfrac1{12}$; $(2,4)\not\to(1,4)$: $\tfrac1{36}$; $(2,4)\not\to(2,2)$: $\tfrac14$; $(4,1)\not\to(2,1)$: $\tfrac1{12}$; $(4,2)\not\to(2,2)$: $\tfrac5{36}$; $(4,2)\not\to(4,1)$: $\tfrac1{36}$; $(4,4)\not\to(2,4)$: $\tfrac19$. In the sum every price $p(t)$ appears with coefficient exactly its probability, so the sum reads: revenue $\le\sum_{t,j}a_{t,j}\,q_j(t)$. Each coefficient $a_{t,j}$ is at most the weight $w_{t,j}$ in this list, and the others are at most $0$: $w_1(1,4)=\tfrac1{36}$, $w_2(1,4)=\tfrac29$, $w_1(2,2)=\tfrac29$, $w_1(2,4)=\tfrac19$, $w_2(2,4)=\tfrac23$, $w_1(4,1)=\tfrac29$, $w_2(4,1)=\tfrac1{36}$, $w_1(4,2)=\tfrac23$, $w_2(4,2)=\tfrac13$, $w_1(4,4)=w_2(4,4)=\tfrac49$. Since $0\le q_j(t)\le1$, revenue is at most $\sum w_{t,j}=\tfrac{122}{36}=\tfrac{61}{18}$, which the menu attains.

**Checked in Lean:** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [revenue 61/18](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGap.lean#L279); [no incentive-compatible, individually rational mechanism for this buyer earns more](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGap.lean#L287); [the deterministic optimum 10/3](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGap.lean#L585).

### Exercise 14.2. One menu entry earns at most the bundle

*Synthesis.* Prove $\mathrm{Rev}[1]=\mathrm{BRev}$ and compute $\mathrm{BRev}$ for the prior of Exercise 14.1. Does the lottery menu respect $\mathrm{Rev}[3]\le3\,\mathrm{BRev}$?

**Solution.** The proof of Theorem 14.1 with $m=1$. The bundle value takes $2,3,4,5,6,8$ with probabilities $\tfrac1{36},\tfrac16,\tfrac14,\tfrac19,\tfrac13,\tfrac19$; price $4$ sells with probability $\tfrac{29}{36}$ and earns $\tfrac{29}9$, which beats every other price ($3$ earns $\tfrac{35}{12}$, $5$ earns $\tfrac{25}9$, $6$ earns $\tfrac83$). So $\mathrm{BRev}=\tfrac{29}9$, and $\tfrac{61}{18}\le3\cdot\tfrac{29}9$.

**Checked in Lean:** In the library at revision `0a095cb` of `main`, merged after the revision these pages otherwise pin, [one entry earns the bundle revenue, for every prior](https://github.com/facebookresearch/atlas-lean/blob/0a095cb7689848504cdd619b1b15f201b9578796/MathlibExt/GameTheory/MechanismDesign/MenuSizeRevenue.lean#L218). In a pull request at commit `273d0ce`, not merged at the snapshot, for the prior of Exercise 14.1: [the bundle revenue is 29/9](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L331); [one entry earns 29/9](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L336); [the lottery menu earns 61/18](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L267); [with three or more entries the optimum is exactly 61/18](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L274); [no menu earns more than 61/18](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExt/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L184); [with three entries, the optimum is at most 3 times the bundle revenue](https://github.com/facebookresearch/atlas-lean/blob/273d0cee9785e3a67f56f9461fac632d836ebdeb/MathlibExtTest/GameTheory/MechanismDesign/LotteryRevenueGapMenuSize.lean#L39).

### Exercise 14.3. Boundary: separate sale and bundling swap rank

Two independent fair goods. Compare separate sale and bundling when each value is in $\{1,2\}$, and when each is in $\{0,1\}$.

**Solution.** $\{1,2\}$: one good earns $\max(1\cdot1,\,2\cdot\tfrac12)=1$, so separate sale earns $2$; the bundle is worth $2,3,4$ with probabilities $\tfrac14,\tfrac12,\tfrac14$, and price $3$ earns $3\cdot\tfrac34=\tfrac94>2$. $\{0,1\}$: one good earns $\tfrac12$, separate sale $1$; the bundle is worth $0,1,2$ and the best price earns $\max(1\cdot\tfrac34,\,2\cdot\tfrac14)=\tfrac34<1$. The ranking depends on the law.

**Checked in Lean:** In the library at revision `de53a1a` of `main`, merged after the revision these pages otherwise pin, [separate sale, values {0,1}](https://github.com/facebookresearch/atlas-lean/blob/de53a1aeab5d2e11d0aaa37038cfb9ed45d0b830/MathlibExtTest/GameTheory/MechanismDesign/TwoGoodPrices.lean#L46); [separate sale, values {1,2}](https://github.com/facebookresearch/atlas-lean/blob/de53a1aeab5d2e11d0aaa37038cfb9ed45d0b830/MathlibExtTest/GameTheory/MechanismDesign/TwoGoodPrices.lean#L54); [bundle, values {1,2}](https://github.com/facebookresearch/atlas-lean/blob/de53a1aeab5d2e11d0aaa37038cfb9ed45d0b830/MathlibExtTest/GameTheory/MechanismDesign/TwoGoodPrices.lean#L62); [bundle, values {0,1}](https://github.com/facebookresearch/atlas-lean/blob/de53a1aeab5d2e11d0aaa37038cfb9ed45d0b830/MathlibExtTest/GameTheory/MechanismDesign/TwoGoodPrices.lean#L71).

## Lesson 15. Capstone: two derivations of every number

**Objectives.** Reproduce every number in the course's opening paragraph twice, by independent methods, from the independent joint law and never from a sample; then refute a stronger claim. **Builds on** Lessons 4–14.

### Exercise 15.1. Two derivations of each expectation

*Basic.* Values are independent and uniform on $[0,1]$. Derive (a) the two-bidder revenue with reserve $r\in[0,1]$, (b) its value at $r=0$ and its maximum, and (c) the three-bidder Vickrey revenue, each in two ways.

**Solution.** (a) *Splitting by qualifying bids.* No bid reaches $r$: revenue $0$. Exactly one does, probability $2r(1-r)$: it pays $r$. Both do: the winner pays the smaller value, and $\mathbb{E}[\min\,\mathbf 1[\min\ge r]]=\int_r^1(1-s)^2ds+r(1-r)^2$. The total is $2r^2(1-r)+\tfrac{(1-r)^3}3+r(1-r)^2=\tfrac{1+3r^2-4r^3}3$. *Virtual surplus.* With $\varphi(v)=2v-1$, the reserve auction allocates to the maximum $M$ when $M\ge r$ and gives value $0$ utility $0$, so revenue is $\mathbb{E}[(2M-1)\mathbf 1[M\ge r]]=\int_r^1(2m-1)\,2m\,dm=\tfrac13+r^2-\tfrac43r^3$, the same polynomial. The polynomial is the revenue only for $r\in[0,1]$: a reserve above $1$ sells nothing, and a negative reserve acts like $r=0$. (b) $r=0$ gives $\tfrac13$, which is also $\mathbb{E}[\min]$ of a $\mathrm{Beta}(1,2)$ variable. The derivative $2r-4r^2$ vanishes at $r=\tfrac12$, giving $\tfrac5{12}$; independently, Lesson 9 says the reserve auction at $\varphi^{-1}(0)=\tfrac12$ is optimal over the whole benchmark class (convention 9) under the same uniform product law: measurable, single-item feasible, Bayesian incentive-compatible, interim individually rational mechanisms with payments integrable jointly and on every legal own-report slice, not only reserve auctions. Capacity alone would not bound the transfers. (c) The middle of three uniforms is $\mathrm{Beta}(2,2)$ with mean $\tfrac12$; its survival integral is $\int_0^1(1-3s^2+2s^3)\,ds=\tfrac12$; and by virtual surplus, $\mathbb{E}[2M_3-1]$ with $M_3\sim\mathrm{Beta}(3,1)$ is $2\cdot\tfrac34-1=\tfrac12$.

**Checked in Lean:** In this directory, [(a) at r=0, (c) the three receipts](Capstone.lean#L25); [(a) the reserve curve by virtual surplus](ReserveVirtual.lean#L112); [(b) 5/12 over the benchmark class](Capstone.lean#L40); [(c) by the survival integral](CapstoneDerivations.lean#L70); [(c) by virtual surplus](ThirdBidderVirtual.lean#L56).

### Exercise 15.2. In expectation, not profile by profile

*Synthesis.* Show $\tfrac12\ge\tfrac5{12}$ and exhibit a profile where the comparison reverses. Then return to Exercises 4.2 and 4.3: use the table of Exercise 4.2(b), which lists every unilateral report of the finite Groves instance, and list every charge that is not normalized, saying which property each one preserves.

**Solution.** $\tfrac12-\tfrac5{12}=\tfrac1{12}>0$; at $(0.8,0.1)$ with third value $0.2$, the reserve auction collects $0.5$ and three-bidder Vickrey $0.2$ (Exercise 11.1). In Exercise 4.2 all $36$ misreports are unprofitable with the Clarke charge and with the opponents-only fee; the fee is not normalized and keeps truthfulness while changing utilities and revenue. In Exercise 4.3 the fee makes truthful utilities $-3$ and $-2$ with nonnegative values: truthfulness is kept, participation is lost.

**Checked in Lean:** In this directory, [5/12](Capstone.lean#L40); [1/2](Capstone.lean#L25); [the profile](CapstoneDerivations.lean#L105); [the Groves deviations](PublicDecision.lean#L40); [a fee that breaks participation](PublicDecision.lean#L79).

### Exercise 15.3. Change a reserve or a tie rule to refute a stronger claim

*Boundary.* Refute each claim with a number: (a) "a common reserve of $\tfrac12$ followed by second price is optimal for any two uniform bidders"; (b) "changing the decision at a bid exactly equal to the reserve changes expected revenue"; (c) "the three-bidder Vickrey auction collects at least as much as the optimal two-bidder auction at every profile".

**Solution.** (a) For bidders uniform on $[0,1]$ and $[0,2]$, second price with common reserve $\tfrac12$ earns $\tfrac{25}{48}$, whether or not a bid equal to the reserve wins, while the optimal auction of Exercise 9.2 earns $\tfrac{31}{48}$ over the benchmark class. The rule that withholds at a bid equal to the reserve is checked to belong to the benchmark class; that the rule in which such a bid buys belongs to it as well is a separate result, not yet public. (b) A bid equal to the reserve has probability $0$ under a density, so expected revenue is unchanged. At such a profile the outcomes differ: with bids $(\tfrac12,\tfrac14)$ one rule sells nothing and the other sells to the first bidder at $\tfrac12$. In general the allocations differ when the highest bid equals $r$, and the charges differ only when $r>0$. (c) Exercise 15.2's profile: for two bidders uniform on $[0,1]$, at $(0.8,0.1)$ the optimal auction sells to the first bidder at $\tfrac12$, the reserve auction's price, while the three-bidder Vickrey auction at $(0.8,0.1,0.2)$ collects $0.2<\tfrac12$.

**Checked in Lean:** In this directory, [(a) 25/48 when a bid equal to the reserve buys](Heterogeneous.lean#L627); [(a) 25/48 when it does not](Heterogeneous.lean#L710); [(a) the second rule is in the benchmark class and 25/48 < 31/48](Heterogeneous.lean#L735); [(b) the two rules at (1/2, 1/4)](Heterogeneous.lean#L725); [(c) the reserve auction and three-bidder Vickrey at the profile](Heterogeneous.lean#L747); [(c) the optimal two-bidder auction itself at the profile: receipt 1/2, more than Vickrey's 1/5](Heterogeneous.lean#L1287).

[Course home](README.md) · Previous: [Frontier](frontier.md)
