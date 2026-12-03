# Reverse unit propagation (RUP)

A clause $C$ is an asymmetric tautology (AT) with
respect to $F$ if unit propagation from $F \land \bar C$ reaches an empty clause. Each literal of
$C$ contributes a unit containing its complement, given by flipping its Boolean polarity.
Duplicate occurrences in each input clause of $F$ are discarded before propagation, so that a
clause with just one distinct literal counts as a unit. The empty clause contributes no units.
See *Efficient Certified RAT Verification*, §2.
