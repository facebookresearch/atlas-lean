# Semantics of positive-form PCTL with weak until

On a labeled countable
discrete-time Markov chain `D` (`Cslib.Probabilistic.DTMC`), this packages a
state-satisfaction relation `s ⊨ φ` with, for each start state `s`, a
path-satisfaction relation `π ⊨ ψ` on the infinite paths from `s`
(`Cslib.Probabilistic.DTMC.InfinitePath`), together with their characterizing
equations: atoms read from the labels, Boolean meanings for atomic negation,
conjunction and disjunction, the path-measure probability clause for `P_J`, the
`○`/strong-until/weak-until equations on paths, and measurability of every
path-formula denotation.

## Sources

- P. Castro, C. Kilmurray and N. Piterman, *Tractable probabilistic μ-calculus that expresses probabilistic temporal logics*, STACS 2015, LIPIcs 30, pp. 211–223, https://doi.org/10.4230/LIPIcs.STACS.2015.211, §2, pp. 212–213 (chain hypotheses, probability bounds, positive syntax, and weak until); §3.2, p. 215, the clause for `t(○φ)` (probabilistic next). V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for probabilistic systems*, SFM 2011, LNCS 6659, §2.2, pp. 3–4 (Definition 3 and path measure), and §6.1, pp. 25–26 (Definitions 12 and 13, in particular the path clauses for next and until and the contrast with the MDP syntax).
