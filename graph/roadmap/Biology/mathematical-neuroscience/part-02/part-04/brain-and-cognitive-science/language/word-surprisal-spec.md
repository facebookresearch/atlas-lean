# Word Surprisal spec

For a probability distribution on finite sentences over a countable vocabulary, the empty
prefix has probability one. After a positive-probability prefix, the next-symbol probability is
its extension mass divided by the prefix mass, with termination using the completed sentence's
mass. Surprisal in any real base `b > 1` is the extended nonnegative value `-log_b P(w | u)`,
with infinity at probability zero. At base two it is `InformationTheory.surprisal`, in bits.
Sentences are lists with an implicit final end symbol, including the empty list; next symbols
are `Option V`, whose `none` constructor is distinct from every vocabulary symbol `some w`.

## Sources

- John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model" (2001), Sections 1 and 4, https://doi.org/10.3115/1073336.1073357; Roger Levy, "Expectation-based syntactic comprehension" (2008), Section 2, Equation (2), https://doi.org/10.1016/j.cognition.2007.05.006; John Hale, "Information-theoretical complexity metrics" (2016), Sections 4.2 and 5.1, https://doi.org/10.1111/lnc3.12196.
