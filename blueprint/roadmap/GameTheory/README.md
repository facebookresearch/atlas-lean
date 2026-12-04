# Game Theory

Game theory studies strategic and combinatorial interaction, equilibria, winning conditions, and optimal play.

## Study mathematical methods for economics and computation

- **[A fifteen-week course: certify an allocation, then find an equilibrium](https://github.com/facebookresearch/atlas-lean/blob/main/docs/teaching/econcs-methods/README.md).** Start with the [greedy algorithm on a matroid](../ComputerScience/greedy-algorithms-and-matroids/matroid-greedy-algorithm/README.md), certify an optimal production plan with [strong duality](../Geometry/convex-geometry/linear-programming/strong-linear-programming-duality.md) and an [exact rational gap checker](../Analysis/convex-analysis-and-variations/rational-lp-gap-checker/README.md), see where fractional matchings beat integral ones through [Edmonds' matching polytope theorem](../GraphTheory/matchings-and-flows/matching-polytope/matching-polytope-eq.md), and finish with [Nash's theorem](noncooperative-games/nash-s-theorem/exists-is-mixed-nash.md) and [competitive equilibrium in an exchange economy](../Economics/general-equilibrium/existence-of-competitive-equilibrium/README.md).

## Explore game theory

The largest part of the subject is [combinatorial games](combinatorial-games/README.md), most of them impartial. The
[Sprague–Grundy theorem](combinatorial-games/sprague-grundy-theorem/README.md) makes every impartial game equivalent to
a Nim heap, and the field works out P-positions and Grundy values game by game, from
[Wythoff's game](combinatorial-games/wythoff-s-game/README.md), whose P-positions are the pairs
$(\lfloor n\varphi \rfloor, \lfloor n\varphi \rfloor + n)$ and their reflections, to variants of Nim, chocolate bar
games and [Sylver Coinage](combinatorial-games/sylver-coinage/README.md), where opening with a prime greater than $3$
wins. The partizan game [Snort](combinatorial-games/snort/README.md) is a second-player win on opposable graphs.
[Social choice](social-choice/README.md) has the theorems of Arrow and of Gibbard and Satterthwaite; with money and quasi-linear utilities, [mechanism design](mechanism-design/README.md) has the revelation principle, Myerson's characterization of incentive-compatible auctions with revenue equivalence and the optimal posted price, Vickrey–Clarke–Groves mechanisms and the Myerson–Satterthwaite impossibility of efficient bilateral trade.
[Cooperative games](cooperative-games/README.md) have the
[Bondareva–Shapley theorem](cooperative-games/bondareva-shapley-theorem/README.md): a game with transferable utility
has a nonempty core exactly when it is balanced.
[Noncooperative games](noncooperative-games/README.md) cover the minimax theorem, Nash's theorem (proved from Brouwer's fixed-point theorem),
potential and congestion games, and the algorithmic theory of the price of anarchy: Wardrop equilibria of
routing games, the bounds $4/3$ and $5/2$ for affine costs, the $H(k)$ price of stability of fair cost
sharing, Braess's paradox and no-regret dynamics.

- [Combinatorial game theory](combinatorial-games/README.md)
- [Cooperative game theory](cooperative-games/README.md)
- [Mechanism design](mechanism-design/README.md)
- [Noncooperative games](noncooperative-games/README.md)
- [Matching markets](matching-markets/README.md)
- [Social choice theory](social-choice/README.md)
- [Not yet classified](not-yet-classified/README.md)
