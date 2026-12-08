# The 0-1 bridge: a CSLib PAC learner is a general-loss PAC learner at `zeroOneLoss`

**The 0-1 bridge: a CSLib PAC learner is a general-loss PAC learner at
`zeroOneLoss`.** Given a 0-1 `(ε, δ)`-learner for `C` over `𝒟`, the same
learner witnesses the general-loss predicate at the 0-1 loss, provided the
class is nonempty (without nonemptiness, the 0-1 error bound is vacuous while
the general-loss side has benchmark zero and need not hold; nonemptiness also
keeps the benchmark finite when carrying the strict failure inequality from
ENNReal to the reals) and every disagreement set is measurable (so each 0-1
risk is the real error). The 0-1 integrability, nonnegativity, and finiteness
facts are derived from measurability and the probability instance during the
proof, not taken as hypotheses. The measurability hypothesis ranges over every
classifier: the CSLib predicate hides its learner, so the statement cannot
restrict to class members or attained outputs. On domains admitting
nonmeasurable classifiers, such as Borel real inputs with `Bool` labels, it
may be unsatisfiable. Direct use is therefore for settings where every
disagreement set is measurable, in particular finite discrete input and label
spaces, or more generally a discrete product measurable space. A
learner-explicit bridge for general Borel domains is a separate statement
and is not introduced in this file. CSLib 0-1 semantics are unchanged: this
is one direction only, at `zeroOneLoss`.
