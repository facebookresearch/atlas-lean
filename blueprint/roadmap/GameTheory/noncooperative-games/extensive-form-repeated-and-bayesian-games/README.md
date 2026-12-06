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
