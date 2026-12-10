# Extensive-form, repeated and Bayesian games

Games with more structure than a single simultaneous move: backward induction and subgame perfection in finite perfect-information trees with their induced normal form, grim trigger in the repeated prisoner's dilemma, finite Bayesian games through their agent normal form, and undiscounted equilibria of stochastic games.

- [Backward induction and subgame perfection](backward-induction-and-subgame-perfection/README.md)
- [Induced normal form of a finite perfect-information tree](induced-normal-form-of-a-finite-perfect-informat/README.md)
- [Grim trigger in the repeated prisoner's dilemma: one-shot incentive inequalities](grim-trigger-in-the-repeated-prisoner-s-dilemma/README.md)
- [Finite Bayesian games and the agent normal form](finite-bayesian-games-and-the-agent-normal-form/README.md)
- [Undiscounted equilibria of multiplayer stochastic games](undiscounted-equilibria-of-stochastic-games.md)
- [Recovering the unnormalized interim utility](cond-interim-mul-marginal-eq-sum.md)

## Timing and information: what can the player observe?

**A threat at two doors.** An entrant can stay Out for payoffs $(1,2)$ or enter via North or South. The incumbent then chooses Fight or Yield. Payoffs (entrant, incumbent) are:

| Door | Fight | Yield |
| --- | --- | --- |
| North | $(0,0)$ | $(3,2)$ |
| South | $(2,2)$ | $(0,0)$ |

First let the incumbent see the door. A move is one action; a pure strategy is a plan for *every* information set at which its owner might move. The plan (Fight after North, Yield after South) deters entry through either door. Together with Out this is Nash: the entrant gets $1$ rather than $0$, and the incumbent cannot affect the outcome by changing its unused plan. But neither threat would be carried out. At North, Yield earns the incumbent $2>0$; at South, Fight earns $2>0$. Looking back one step, the entrant compares $3,2,1$ and chooses North. The unique subgame-perfect profile specifies Fight at South even though South is never reached. [Backward induction](backward-induction-and-subgame-perfection/exists-is-backward-induction-is-subgame.md) applies to a finite perfect-information tree; no chance moves are needed here.

*Change one assumption:* the incumbent now learns that entry occurred, but not which door was used. Put its two nodes in **one information set** with the same available actions. Neither node can start a subgame that cuts this set. The old continuation is not even a strategy: one information set cannot prescribe both Yield and Fight. Given conditional probability $q$ of North, Yield earns $2q$ and Fight earns $2(1-q)$. The right comparison now depends on a belief, not on two separate node-by-node maxima. Hiding the door does not remove the payoffs from the game; it removes the ability to condition on the door.

**A first-price auction by hand.** Two bidders simultaneously bid 0 or 1 for one object. High bid wins and pays its bid; a fair coin breaks ties. A bidder's private type is its value, either $1$ or $3/2$; utility is value minus payment if it wins, zero otherwise. The common prior is a product: independently for each bidder, the low type has probability $1/4$. A strategy is a bid *for each type*. A Bayesian Nash equilibrium maximizes each positive-probability type's conditional expected utility against the other bidder's plan.

Try the symmetric plan $1\mapsto0$, $3/2\mapsto1$. Conditional on either own type, the rival bids 0 with probability $1/4$. Bidding 0 wins with probability $1/8$ (half of the low-type ties); bidding 1 wins with probability $1/4+(3/4)/2=5/8$. The low type compares $1/8$ with $0$; the high type compares $3/16$ with $5/16$. Both prescribed bids pass, and these are all feasible deviations. The [interim-utility identity](cond-interim-mul-marginal-eq-sum.md) explains the conditioning: joint-prior-weighted utility on the slice of profiles with your type equals its marginal probability times your conditional utility. With correlated types one cannot silently substitute the unconditional opponent frequencies.

*Belief test:* hold bids, payoffs and the rival's type-to-bid rule fixed but give the rival's low type probability $3/4$. The high type now compares $9/16$ from bidding 0 with $7/16$ from bidding 1. The old bid was a best response to a distribution, not a dominant strategy.

**When is there a last round?** Repeat the prisoner's dilemma with observed actions, no binding agreements, and stage payoffs $(3,3)$ for mutual cooperation, $(1,1)$ for mutual defection, and $(5,0)$ for the lone defector and cooperator (reversed if their roles reverse). Defection strictly dominates in the stage game. In a commonly known finite horizon the last round is mutual defection after every history. Its fixed payoffs cannot reward the previous round's cooperation, so induction gives defection at every history. This argument uses the stage game's unique equilibrium; a last date alone does not prove it for all games.

With no last round and a common discount factor $0\le\delta<1$, try **grim trigger**: cooperate until any defection, then defect forever. On the cooperative path, keeping the promise pays $3/(1-\delta)$; defecting once and then facing punishment pays $5+\delta/(1-\delta)$. Cooperation is optimal exactly when $\delta\ge1/2$. After a defection, the punishment is credible: defecting gives $1$ instead of $0$ now with the same continuation. Thus the [one-shot incentive tests](grim-trigger-in-the-repeated-prisoner-s-dilemma/one-shot-incentives-iff.md) hold at every history at and above the threshold. In this discounted game any first defection on a cooperative path faces the same comparison; always defecting is also an equilibrium. Patience permits cooperation, not a unique prediction.

Reading: Osborne and Rubinstein (1994), §§2.6, 6.1–6.2, 6.4, 8.2–8.5, 8.10 and 11.1; [Yale ECON 159, lecture 18](https://oyc.yale.edu/economics/econ-159/lecture-18).

- [History](history.md)

- [Is Subgame Perfect](is-subgame-perfect.md)

- [One Shot](one-shot-2.md)

- [Joint](joint.md)

- [One Shot](one-shot.md)

- [Policy](policy.md)

- [Abs value le](abs-value-le.md)

- [Abs value sub le of prefix](abs-value-sub-le-of-prefix.md)

- [Deviate](deviate.md)

- [History At](history-at.md)

- [One-shot deviation principle](is-subgame-perfect-iff-one-shot.md)

- [Value](value.md)

- [Value rec](value-rec.md)

- [In Cell](in-cell.md)

- [Is Bayes Consistent At](is-bayes-consistent-at.md)

- [Is Belief At](is-belief-at.md)

- [Is Below](is-below.md)

- [Is Perfect Information](is-perfect-information.md)

- [Is Subgame Root](is-subgame-root-2.md)

- [Relabel](relabel-2.md)

- [Is Singleton Entry](is-singleton-entry.md)

- [Is Subgame Perfect](is-subgame-perfect-2.md)

- [Is Nash](is-nash.md)

- [Is Subgame Root](is-subgame-root.md)

- [A subgame of a subgame is a subgame](graft.md)

- [No Absentmindedness](no-absentmindedness.md)

- [No Cell Cut](no-cell-cut.md)

- [Is Below of same Cell](is-below-of-same-cell.md)

- [Occurrence](occurrence.md)

- [Same Cell](same-cell.md)

- [Symm](symm.md)

- [Cell Indicator](cell-indicator.md)

- [Cell Occurrences](cell-occurrences.md)

- [Cell Posterior](cell-posterior.md)

- [Cell Posterior eq occurrence Reach div enter Prob](cell-posterior-eq-occurrence-reach-div-e.md)

- [Cell Reach](cell-reach.md)

- [Cell Reach eq to Real enter Prob](cell-reach-eq-to-real-enter-prob.md)

- [Enter Prob](enter-prob.md)

- [Uniqueness](eq-cell-posterior.md)

- [Expected Payoff eq of map eq pure](expected-payoff-eq-of-map-eq-pure.md)

- [Graft](graft-2.md)

- [Graft injective](graft-injective.md)

- [Graft root](graft-root.md)

- [Silence off path](is-bayes-consistent-at-of-cell-reach-eq.md)

- [Is Below graft iff](is-below-graft-iff.md)

- [Is Below total of common extension](is-below-total-of-common-extension.md)

- [Is Subgame Root root](is-subgame-root-root.md)

- [Leaf Occurrence](leaf-occurrence.md)

- [Leaf Occurrence injective](leaf-occurrence-injective.md)

- [No Cell Cut root](no-cell-cut-root.md)

- [Not is Belief At cell Posterior of cell Reach eq zero](not-is-belief-at-cell-posterior-of-cell.md)

- [Occurrence Reach](occurrence-reach.md)

- [Occurrence Reach Real](occurrence-reach-real.md)

- [Occurrence Reach chance some](occurrence-reach-chance-some.md)

- [Occurrence Reach decision some](occurrence-reach-decision-some.md)

- [Occurrence Reach leaf Occurrence](occurrence-reach-leaf-occurrence.md)

- [Payoff Law](payoff-law.md)

- [Payoff Law relabel](payoff-law-relabel.md)

- [Relabel](relabel.md)

- [Root](root.md)

- [Root Label](root-label.md)

- [Root-label reconstruction under relabelling](root-label-subtree-at-relabel.md)

- [Same Cell graft iff](same-cell-graft-iff.md)

- [Subtree At](subtree-at.md)

- [Subtree At graft](subtree-at-graft.md)

- [Subtree At leaf Occurrence](subtree-at-leaf-occurrence.md)

- [Disjoint reach events](sum-occurrence-reach-cell-occurrences.md)

- [To Strategic Game payoff of payoff Law](to-strategic-game-payoff-of-payoff-law.md)

- [Unrelabel Occ](unrelabel-occ.md)

- [Unrelabel Occ injective](unrelabel-occ-injective.md)

- [History](history-2.md)

- [Is Subgame Perfect](is-subgame-perfect-3.md)

- [Is Nash](is-nash-2.md)

- [Profile](profile.md)

- [Strategy](strategy.md)

- [Cont Payoff](cont-payoff.md)

- [Cont Payoff congr](cont-payoff-congr.md)

- [Cont Payoff eq of play eq](cont-payoff-eq-of-play-eq.md)

- [Existence](exists-is-subgame-perfect.md)

- [The one-shot deviation principle for finite repetitions](is-subgame-perfect-iff-one-shot-2.md)

- [Unique stage equilibrium](is-subgame-perfect-iff-play-eq-of-unique.md)

- [Is Subgame Perfect of play eq](is-subgame-perfect-of-play-eq.md)

- [Zero horizon](is-subgame-perfect-zero.md)

- [Past Payoff](past-payoff.md)

- [Play](play.md)

- [Play update](play-update.md)

- [Subgame](subgame.md)

- [Subgame is Nash iff](subgame-is-nash-iff.md)

- [Last round, arbitrary history](subgame-is-nash-iff-of-length-succ.md)

- [The last-round residual game](subgame-payoff-of-length-succ.md)

- [Is Cooperative](is-cooperative.md)

- [Friedman's theorem with a public lottery](friedman-folk-theorem.md)

- [Friedman's theorem for the convex hull](friedman-folk-theorem-convex-hull.md)

- [The incentive condition is necessary](incentive-of-is-subgame-perfect.md)

- [Exact characterization](is-subgame-perfect-nash-reversion-profil.md)

- [Nash Reversion Profile](nash-reversion-profile.md)

- [Nash reversion is subgame perfect](nash-reversion-profile-is-subgame-perfec.md)

- [One Shot Value nash Reversion Profile](one-shot-value-nash-reversion-profile.md)

- [One Shot Value update of is Cooperative](one-shot-value-update-of-is-cooperative.md)

- [One Shot Value update of not is Cooperative](one-shot-value-update-of-not-is-cooperat.md)

- [Promised Value](promised-value.md)

- [Promised Value After](promised-value-after.md)

- [Target Payoff](target-payoff.md)

- [Exact expected payoffs of Nash reversion](value-nash-reversion-profile.md)

- [Value nash Reversion Profile nil](value-nash-reversion-profile-nil.md)

- [Abs payoff le](abs-payoff-le.md)

- [Grim](grim.md)

- [Grim apply eq true iff](grim-apply-eq-true-iff.md)

- [The subgame-perfection criterion for grim trigger](grim-is-subgame-perfect-iff.md)

- [Grim trigger in the `(5, 3, 1, 0)` prisoner's dilemma](grim-is-subgame-perfect-iff-half-le.md)

- [Next comm](next-comm.md)

- [One Shot grim at iff](one-shot-grim-at-iff.md)

- [The one-period test of grim trigger is the automaton test](one-shot-grim-iff.md)

- [The one-period test in closed form](one-shot-grim-iff-le.md)

- [Payoff grim history At](payoff-grim-history-at.md)

- [State](state.md)

- [Punishment is absorbing](state-append-of-eq-punish.md)

- [Cooperation iff pristine](state-eq-coop-iff.md)

- [State grim cons](state-grim-cons.md)

- [State history At grim](state-history-at-grim.md)

- [State surjective](state-surjective.md)

- [Value eq of payoff eq](value-eq-of-payoff-eq.md)

- [Actual value of grim trigger](value-grim.md)

- [Implements](implements.md)

- [All Coop](all-coop.md)

- [Both Cooperated](both-cooperated.md)

- [Both Cooperated all Coop ne](both-cooperated-all-coop-ne.md)

- [Both Cooperated eq true iff](both-cooperated-eq-true-iff.md)

- [Defect Alone](defect-alone.md)

- [Defect Alone eq update](defect-alone-eq-update.md)

- [Two histories, one signal history](exists-histories-signal-eq.md)

- [Exact monitoring boundary](exists-implements-iff.md)

- [Grim all Coop](grim-all-coop.md)

- [Grim defect Alone](grim-defect-alone.md)

- [Grim eq all](grim-eq-all.md)

- [One public bit implements grim trigger](implements-both-cooperated.md)

- [Perfect monitoring implements grim trigger](implements-id.md)

- [No signal-measurable rule reproduces one player's grim action](not-exists-signal-rule-eq-grim.md)

- [The monitoring boundary](not-implements.md)

- [Signals](signals.md)

- [Act](act.md)

- [Info](info.md)

- [Is Winning Strategy](is-winning-strategy.md)

- [Position](position.md)

- [Is Nash](is-nash-3.md)

- [Sub](sub.md)

- [Action At](action-at.md)

- [Of Plan](of-plan.md)

- [Of Plan to Plan](of-plan-to-plan.md)

- [To Plan](to-plan.md)

- [Arity At](arity-at.md)

- [Opposing winners are impossible](eq-of-is-winning-strategy.md)

- [Exactly one player can force a win](exists-unique-is-winning-strategy.md)

- [The embedding has perfect information](is-perfect-information-to-extensive-form.md)

- [Is Subgame Root to Extensive Form](is-subgame-root-to-extensive-form.md)

- [Not is Winning Strategy of ne](not-is-winning-strategy-of-ne.md)

- [Point-mass payoff law for complete plans](payoff-law-to-extensive-form.md)

- [Point-mass payoff law for tree profiles](payoff-law-to-extensive-form-to-plan.md)

- [Root-label reconstruction for the embedding](root-label-to-extensive-form-some.md)

- [To Extensive Form](to-extensive-form.md)

- [To Strategic Game payoff to Extensive Form](to-strategic-game-payoff-to-extensive-fo.md)

- [History](history-3.md)

- [Is Subgame Perfect](is-subgame-perfect-4.md)

- [Value update le](value-update-le.md)

- [Profile](profile-2.md)

- [Abs horizon Value succ sub le](abs-horizon-value-succ-sub-le.md)

- [Abs period Expectation le](abs-period-expectation-le.md)

- [Action Prob](action-prob.md)

- [Action Prob nonneg](action-prob-nonneg.md)

- [Cauchy Seq horizon Value](cauchy-seq-horizon-value.md)

- [Horizon Value](horizon-value.md)

- [Horizon Value After](horizon-value-after.md)

- [Horizon Value congr](horizon-value-congr.md)

- [The horizon value is the normalized discounted sum of period expectations:](horizon-value-eq-truncated-value.md)

- [One-shot verification of subgame perfection](is-subgame-perfect-of-one-shot.md)

- [Le sum mul of le](le-sum-mul-of-le.md)

- [One Shot Value](one-shot-value.md)

- [Period Expectation](period-expectation.md)

- [Sum action Prob](sum-action-prob.md)

- [Sum mul le of le](sum-mul-le-of-le.md)

- [The expected normalized payoff exists](tendsto-horizon-value.md)

- [The expected normalized payoff after the lottery outcome exists](tendsto-horizon-value-after.md)

- [Tendsto horizon Value After sum](tendsto-horizon-value-after-sum.md)

- [Value](value-2.md)

- [Value After](value-after.md)

- [Bellman decomposition after the lottery](value-after-eq-sum.md)

- [Verification by one-period bounds](value-after-le-of-one-shot-value-le.md)

- [Value congr](value-congr.md)

- [Promised values that are attained are the actual values](value-eq-and-value-after-eq-of-one-shot.md)

- [The value is the normalized discounted series of period expectations](value-eq-discounted-value.md)

- [Bellman decomposition before the lottery](value-eq-sum.md)

- [Classic](classic.md)

- [Classic defects of is Subgame Perfect](classic-defects-of-is-subgame-perfect.md)

- [Classic exists is Subgame Perfect](classic-exists-is-subgame-perfect.md)

- [The finitely repeated prisoner's dilemma `(5, 3, 1, 0)`](classic-is-subgame-perfect-iff.md)

- [Classic reward lt temptation](classic-reward-lt-temptation.md)

- [Classic sucker lt punishment](classic-sucker-lt-punishment.md)

- [Existence](finite-always-defect-is-subgame-perfect.md)

- [Every subgame-perfect equilibrium defects at every nonterminal history](finite-defects-of-is-subgame-perfect.md)

- [Existence](finite-exists-is-subgame-perfect.md)

- [Finitely repeated prisoner's dilemma](finite-is-subgame-perfect-iff.md)

- [Zero horizon](finite-is-subgame-perfect-zero.md)

- [The last round at an arbitrary history](finite-subgame-is-nash-iff-of-length-suc.md)

- [Defection is strictly dominant](is-strictly-dominant-false.md)

- [Unique equilibrium](symmetric-game-stage-is-nash-iff.md)

- [Signaling Game](signaling-game.md)

- [Is Bayes Consistent At](is-bayes-consistent-at-2.md)

- [Is Sender Strategy](is-sender-strategy.md)

- [Is Weak PBE](is-weak-pbe.md)

- [Belief eq finite Posterior](belief-eq-finite-posterior.md)

- [Sender Value le](sender-value-le.md)

- [Cell Reach](cell-reach-2.md)

- [Cell Reach eq finite Evidence](cell-reach-eq-finite-evidence.md)

- [Uniqueness](eq-finite-posterior-of-is-bayes-consiste.md)

- [Exists is Belief is Bayes Consistent At](exists-is-belief-is-bayes-consistent-at-2.md)

- [Exists is Belief is Bayes Consistent At eq one](exists-is-belief-is-bayes-consistent-at.md)

- [Exists mem support history Law](exists-mem-support-history-law.md)

- [History Law](history-law.md)

- [Conditioning the history law on an information set](history-law-filter-apply.md)

- [Info Set](info-set.md)

- [Is Bayes Consistent At finite Posterior](is-bayes-consistent-at-finite-posterior.md)

- [Silence off path](is-bayes-consistent-at-of-cell-reach-eq-2.md)

- [Is Belief finite Posterior](is-belief-finite-posterior.md)

- [Not exists mem support history Law](not-exists-mem-support-history-law.md)

- [Not is Belief finite Posterior of cell Reach eq zero](not-is-belief-finite-posterior-of-cell-r.md)

- [Reach](reach.md)

- [Receiver Value](receiver-value.md)

- [Sender Payoff eq sender Value of pos](sender-payoff-eq-sender-value-of-pos.md)

- [Sender Value](sender-value.md)

- [Sender Value le of forall](sender-value-le-of-forall.md)

- [Sum reach](sum-reach.md)
