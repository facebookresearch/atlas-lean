# Local alignment of two finite Markov chains

Arratia and Waterman's Theorems 1″ and 2″ extend the alignment growth and large-deviation results to two independent letter sequences with the same irreducible, aperiodic transition matrix on a finite alphabet. Their initial laws may differ. The score is either the original alignment score or the general score with subadditive gap costs of Section 4, with symmetry required for the growth regimes in Theorem 1″, but not for the upper-tail bound in Theorem 2″. For the concatenation argument defining the growth constant $a$, start the pair chain in equilibrium; coupling shows that the limiting mean score per letter does not depend on the initial laws.

Theorem 1″ gives the positive linear and negative logarithmic regimes of the corresponding independent-letter theorems, using the rate for the pair chain. Theorem 2″ extends their exponential upper-tail estimate above $a$. When the transition matrix has zero entries, the exponential rate at a fixed level need not be the same for each deterministic initial pair state: at the perfect-match level a mismatching first pair can already make the event impossible. Section 5 uses the minimum-start probability to define the rate in (22), then a bound with its left limit in (23) for an upper estimate uniform over initial states. This is distinct from asserting a single fixed-start rate at every level.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../../markov-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Ergodic finite Markov chain](../../../markov-chains/convergence-theorem-for-finite-markov-chains/is-ergodic.md)
- [Align Score](align-score.md)
- [Window](window.md)
- [Local alignment with general scores and gap costs](local-alignment-with-general-scores-and-gap-costs.md)

## Proof depends on

- [Azuma's inequality](../../../concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Stationary law from a return cycle](../../../markov-chains/convergence-theorem-for-finite-markov-chains/stationary-law-from-a-return-cycle.md)

## Expansion

Separate concentration for scores of the pair chain from equilibrium coupling and the growth regimes. Prove the rate and the bound uniform over initial pair states with the correct threshold slack; distinguish strictly positive transitions from the general irreducible aperiodic case. For the lower logarithmic estimate, explain the use of independent blocks of excursions between returns rather than assuming independence of adjacent blocks of Markov letters. Use the score-specific estimates when passing from the global to the local score.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 5, pp. 214–220, equations (22)–(23), Theorems 1″ and 2″.
