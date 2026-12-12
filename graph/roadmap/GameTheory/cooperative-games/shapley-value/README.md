# Shapley value

The Shapley value (Shapley 1953) divides the worth of the grand coalition of a game with transferable utility among the players. It is the only linear rule that is efficient, symmetric and gives nothing to null players; on a fixed finite player set this follows from the basis of unanimity games, and the value is given by Shapley's formula, the average of a player's marginal contributions over all orders of arrival of the players. Aumann and Shapley (1974) extended the value to games with a continuum of players.

- [Cooperative game with transferable utility](coop-game.md)
- [Null player](is-null-player.md)
- [Efficient value](is-efficient.md)
- [Symmetric value](is-symmetric.md)
- [Null player axiom](satisfies-null-player-axiom.md)
- [Unanimity game](unanimity.md)
- [Unanimity zero](unanimity-zero.md)
- [Unanimity char Fun](unanimity-char-fun.md)
- [Char Fun add](char-fun-add.md)
- [Char Fun smul](char-fun-smul.md)
- [Char Fun zero](char-fun-zero.md)
- [Char Fun sum](char-fun-sum.md)
- [Möbius coefficient](mobius-coeff.md)
- [Mobius Coeff empty](mobius-coeff-empty.md)
- [Möbius inversion on the subset lattice](mobius-inversion.md)
- [Unanimity expansion](game-expansion.md)
- [Unanimity null of not mem](unanimity-null-of-not-mem.md)
- [Forced payoffs in a unanimity game](forced-unanimity.md)
- [Mobius Coeff add](mobius-coeff-add.md)
- [Mobius Coeff smul](mobius-coeff-smul.md)
- [Existence and uniqueness of the Shapley value](shapley-characterization.md)

## Shapley's formula

- [Shapley weight](shapley-weight.md)
- [Shapley's formula](shapley-formula.md)
- [Telescoping of the Shapley weights](shapley-weight-telescope.md)
- [Shapley's formula is efficient](shapley-formula-is-efficient.md)
- [Shapley's formula is symmetric](shapley-formula-is-symmetric.md)
- [Shapley's formula gives nothing to null players](shapley-formula-satisfies-null-player-ax.md)
- [The Shapley value is given by Shapley's formula](eq-shapley-formula.md)

## Weber set and core geometry

- [Weber set](weber-set.md)
- [The core is contained in the Weber set](core-subset-weber-set.md)
- [A game whose marginal vectors are all core allocations is convex](convex-of-marginal-vectors-in-core.md)
- [A game is convex exactly when its core equals its Weber set](convex-iff-core-eq-weber-set.md)

## Exact Shapley payoffs need every value query

- [Deterministic adaptive value-query algorithm](query-tree.md)
- [The answer of a query tree on a game](run.md)
- [The coalitions a query tree asks for on a game](queries.md)
- [Agreement on asked coalitions forces equal answers and equal query traces](run-eq-and-queries-eq-of-agree.md)
- [Ask a list of coalitions, then answer from the replies](ask-all.md)
- [The game worth `1` on one nonempty coalition and `0` elsewhere](indicator-game.md)
- [The coefficient of one worth in a Shapley payoff](shapley-formula-indicator-game.md)
- [Every correct deterministic algorithm asks for every nonempty coalition, on every game](mem-queries-of-computes.md)
- [Every nonempty coalition is asked on the zero game](mem-queries-zero-of-computes.md)
- [Lower bound `2 ^ n - 1`](card-le-card-to-finset-queries-of-comput.md)
- [Lower bound on the number of queries, counted with repetition](card-le-length-queries-of-computes.md)
- [The table reader](table-reader.md)
- [Attainment of the `2 ^ n - 1` query bound](exists-computes-length-queries.md)

## An executable list of all coalitions of `n` players

- [All coalitions of `n` players, as a list](coalitions.md)
- [There are `2 ^ n` coalitions of `n` players](length-coalitions.md)
- [A sum over the coalition list equals the sum over all coalitions](sum-coalitions.md)
- [Number of coalitions containing a fixed player](card-filter-mem.md)

## Shapley payoffs from a table of worths

- [Shapley weight in a field](table-weight.md)
- [Shapley's subset formula on a table](table-shapley.md)
- [Timed factorial table](factorial-table.md)
- [Timed Shapley weight table](weight-table.md)
- [One Shapley payoff from a table](shapley-coord.md)
- [All Shapley payoffs from a table](shapley-table.md)
- [Return value of one payoff computation](shapley-coord-ret.md)
- [Counted events of one payoff computation](shapley-coord-time.md)
- [The table algorithm computes the subset formula over every field](shapley-table-ret.md)
- [Agreement with the library's Shapley value](shapley-table-ret-real.md)
- [Ring homomorphisms commute with the table algorithm](shapley-table-ret-map.md)
- [Exact counted events of the table algorithm](shapley-table-time.md)
- [Explicit `6 * n * 2 ^ n + 2` bound on counted events](shapley-table-time-le.md)
- [Quadratic bound in the table length `L = 2 ^ n`](shapley-table-time-le-sq.md)

## Additive, superadditive and cohesive games

- [Additive game](is-additive.md)
- [Superadditive game](is-superadditive.md)
- [Additivity through standalone worths](is-additive-iff-char-fun-eq-sum-singleto.md)
- [Additivity is additivity over disjoint unions](is-additive-iff-char-fun-union.md)
- [Exact partition sums in an additive game](sum-parts-eq.md)
- [Additive games are cohesive](is-cohesive.md)
- [Monotone additive games on a finite player set](monotone-iff.md)
- [Sum le char Fun sup](sum-le-char-fun-sup.md)
- [Superadditive games are cohesive](is-cohesive-2.md)
- [Core allocations of a zero-sum game are exact on every coalition](char-fun-eq-sum-of-zero-sum.md)
- [A zero-sum game with a nonempty core is additive](is-additive-of-zero-sum.md)
- [A zero-sum game that is not additive has an empty core](not-exists-is-core-allocation-of-zero-su.md)

## The Shapley value of a two-player game, and a value that is not individually rational

- [The Shapley value of a two-player game](shapley-formula-fin-two.md)
- [Individual rationality of the two-player Shapley value](shapley-formula-individually-rational-fi.md)
- [Two players with standalone worths `1` and `1` and grand worth `0`](subadditive-pair.md)
- [Shapley Formula subadditive Pair](shapley-formula-subadditive-pair.md)
- [Not exists is Core Allocation subadditive Pair](not-exists-is-core-allocation-subadditiv.md)
- [Exists shapley Formula lt char Fun singleton](exists-shapley-formula-lt-char-fun-singl.md)

## The additive axiomatic characterization of the Shapley value

- [Dummy player](is-dummy.md)
- [Interchangeable players](are-interchangeable.md)
- [Cohesive game](is-cohesive-3.md)
- [Char Fun singleton](char-fun-singleton.md)
- [A null player is a dummy](is-dummy-2.md)
- [Null players are the dummies of standalone worth zero](is-null-player-iff-is-dummy-and.md)
- [Smul](smul.md)
- [Interchangeable players can be swapped](char-fun-swap-image.md)
- [Symmetry axiom for Shapley's formula](shapley-formula-eq-of-are-interchangeabl.md)
- [Shapley's formula on a unanimity game](shapley-formula-unanimity.md)
- [Dummy axiom for Shapley's formula](shapley-formula-of-is-dummy.md)
- [Eq of sum powerset eq](eq-of-sum-powerset-eq.md)
- [Uniqueness of unanimity coefficients](mobius-coeff-unique.md)
- [Möbius coefficients of a unanimity game](mobius-coeff-unanimity.md)
- [Mobius Coeff sum](mobius-coeff-sum.md)
- [The unanimity games of the nonempty coalitions are linearly independent](linear-independent-unanimity.md)
- [Scaled unanimity games force their payoffs](eq-ite-of-smul-unanimity.md)
- [Is Cohesive zero](is-cohesive-zero.md)
- [Add](add.md)
- [Nonnegatively scaled unanimity games are cohesive](is-cohesive-smul-unanimity.md)
- [Sum char Fun singleton le](sum-char-fun-singleton-le.md)
- [Uniqueness of the Shapley value among additive values](eq-shapley-formula-of-additive.md)
- [Proposition 293.1 with the value of Definition 291.2](eq-average-marginal-of-additive.md)
- [Proposition 293.1 of Osborne and Rubinstein (1994)](shapley-additive-characterization.md)
- [Proposition 293.1 on cohesive games](eq-shapley-formula-of-additive-on-cohesi.md)

## Interchangeable players as swap invariance, and the Shapley value from dividends

- [Swap invariance makes players interchangeable](are-interchangeable-of-char-fun-swap-ima.md)
- [Interchangeable players are the players a transposition leaves the game fixed for](are-interchangeable-iff-char-fun-swap-im.md)
- [The Shapley value shares each dividend equally among its coalition](shapley-formula-eq-sum-mobius-coeff-div.md)

## Nonnegative combinations of unanimity games are superadditive

- [Unanimity games are superadditive](is-superadditive-unanimity.md)
- [Nonnegative combinations of unanimity games are superadditive](is-superadditive-sum-smul-unanimity.md)
- [Nonnegative combinations of unanimity games are cohesive](is-cohesive-sum-smul-unanimity.md)

## Marginal vectors of unnormalized tables and the order-count identity

- [Marginal vector of a table](table-marginal-vector.md)
- [Marginal Vector eq table Marginal Vector](marginal-vector-eq-table-marginal-vector.md)
- [Normalization of a table](normalize-table.md)
- [Constant shifts do not change marginal vectors](table-marginal-vector-add-const.md)
- [Table Marginal Vector eq marginal Vector normalize Table](table-marginal-vector-eq-marginal-vector.md)
- [Telescoping along a prefix for a table](sum-table-marginal-vector-order-prefix.md)
- [The marginal payments of a table sum to `w(N) - w(∅)`](sum-table-marginal-vector.md)
- [Orders counted by predecessor coalitions](sum-factorial-mul-factorial.md)
- [The subset-formula weights add up to one](sum-factorial-mul-factorial-div.md)

## Related topics

- [Bondareva–Shapley theorem](../bondareva-shapley-theorem/README.md): the core, the other classical solution concept for TU games.
