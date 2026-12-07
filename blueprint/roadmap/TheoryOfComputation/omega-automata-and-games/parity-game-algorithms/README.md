# Parity game algorithms

Algorithms for computing the winning regions of finite parity games, and the limits of the known approaches. Parity
games are solvable in quasipolynomial time, by play summaries (reachability games on a product with one player's statistics, or, with the
opponent's statistics, a strong separating safety automaton of quasipolynomial size), by
progress measures over quasipolynomial universal trees, and by a quasipolynomial variant of the recursive attractor
algorithm; every strong separating safety automaton contains a universal tree, which bounds that use of separating automata from
below. Whether parity games can be solved in polynomial time is open. The games themselves, attractors and
positional determinacy are in [parity games](../parity-games/README.md).

- [Separating automata for parity games](separating-automata-for-parity-games.md)
- [Solving parity games with a separating automaton](solving-parity-games-with-a-separating-automaton.md)
- [i-sequences and records](i-sequences-and-records.md)
- [Long i-sequences detect the winner of a positional play](i-sequences-detect-the-winner-of-positional-plays.md)
- [Records witness i-sequences](records-witness-i-sequences.md)
- [The record automaton decides parity games](the-record-automaton-decides-parity-games.md)
- [Parity games are solvable in quasipolynomial time](parity-games-are-solvable-in-quasipolynomial-time.md)
- [Parity games with few priorities are solvable in polynomial time](parity-games-with-few-priorities-are-solvable-in.md)
- [Ordered and universal trees](ordered-and-universal-trees/README.md)
- [Progress measures](progress-measures/README.md)
- [Separating automata and universal trees have the same size](separating-automata-and-universal-trees-have-the-same.md)
- [Quasipolynomial lower bound on separating safety automata](quasipolynomial-lower-bound-on-separating-safety-automata.md)
- [A quasipolynomial attractor decomposition algorithm](a-quasipolynomial-attractor-decomposition-algorithm.md)
- [Evaluation](evaluation.md)
- [Evaluation Lt](evaluation-lt.md)
- [Extend](extend.md)
- [Stop Strategy](stop-strategy.md)
- [Admissible](admissible.md)
- [Stopped Evaluation](stopped-evaluation.md)
- [Evaluations](evaluations.md)
- [Odd Adam Cycle](odd-adam-cycle.md)
- [Residual Serial](residual-serial.md)
- [Switches](switches.md)
- [No Improving](no-improving.md)
- [Improvement Specification](improvement-specification.md)
- [Encode Nat](encode-nat.md)
- [Encode Result](encode-result.md)
- [Machine Run](machine-run.md)
- [Strategy improvement for parity games](strategy-improvement-for-parity-games.md)
- [Polynomial-time solvability of parity games](polynomial-time-solvability-of-parity-games.md)

## Zielonka's recursive solver

- [Zielonka's recursive parity game solver](zielonka-solve.md)
- [Correctness of Zielonka's recursive solver](zielonka-solver-wanted.md)

## Parity Records

- [Checking an i-sequence by interval maxima](is-isequence-iff-interval-sup.md)
- [Characterization of the record threshold](record-top-eq-iff.md)
- [Recognizing the initial record](eq-initial-iff.md)
- [Computing the updated entries from the eligible indices](update-entry-of-eligible.md)
- [When an update declares a win](declared-win-update-iff.md)

## Separating automata for parity games

- [Satisfies Parity From iff all Reachable Closed Walks Even](satisfies-parity-from-iff-all-reachable.md)
- [Accepts iff](accepts-iff.md)
