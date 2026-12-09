# Impartial nominations

A rule that picks one winner among $n \ge 2$ agents from each agent's nomination of another agent, and that is impartial (no agent's own nomination affects whether that agent wins), depends only on the vote counts if and only if it is constant.

## Idea

Impartiality lets an agent's ballot decide between other candidates but never his own fate. Holzman and Moulin show that if ballots are also anonymous, so that only the number of nominations each agent receives matters, the winner cannot depend on the nominations at all. They also show that no impartial rule both gives the prize to an agent nominated by everyone else and never gives it to an agent nominated by nobody: averaging a rule over all renamings of the agents yields a symmetric randomized rule, and a counting argument over nomination graphs with one cycle forces such a rule to give a unanimous nominee probability exactly $(n - 1)/n$.

## Statements

- [Impartial rules with anonymous ballots are constant](impartial-anonymous-ballot-rules-are-constant.md)
- [No impartial nomination rule satisfies both unanimity axioms](no-impartial-rule-satisfies-both-unanimities.md)
- [A unanimous nominee wins with probability (n − 1)/n under symmetric impartial rules](symmetric-impartial-rules-and-unanimous-nominees.md): the randomized step
- [No monotone impartial nomination rule excludes no one and is negatively unanimous](no-monotone-impartial-rule-excludes-no-one-and-is-negatively-unanimous.md): the corollary for monotone rules
- [Nomination rules and their axioms](nomination-rule.md): the model and the axioms
- [Randomized nomination rules and symmetrization](randomized-nomination-rule.md): the randomized model

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>.
