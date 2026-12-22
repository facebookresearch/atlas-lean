# Exact stability probability after independent priority refinements

Fix a full
assignment with strict applicant preferences. At each hospital $h$ its lowest occupied
priority tie has $a_h$ incumbents and $b_h$ interested outsiders. Record separately whether
any strictly higher-priority outsider prefers a move there. In a uniform tie order, the
incumbent ranks among these $a_h+b_h$ relevant people form a uniform $a_h$-subset. If
there is any strict challenger, no refinement is stable. Otherwise exactly one global
incumbent-rank placement is stable: every such tie has all its incumbents first. For
independent uniform refinements the stability probability is therefore the reciprocal of
$\prod_h\binom{a_h+b_h}{a_h}$. This counts rank placements; identities within either side
of a tie can still be permuted. It includes ties with no interested outsiders.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, Exercise 10.10, p. 190, concerns hospital assignments. The stable rank placements are counted here. With no strict challenger, the stable fraction is the reciprocal of the number of placements.
