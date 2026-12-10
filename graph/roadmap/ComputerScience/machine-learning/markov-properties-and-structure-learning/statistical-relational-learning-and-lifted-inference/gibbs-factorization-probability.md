# Finite relational Markov logic networks

A finite family of first-order formulas with
real log-weights defines a strictly positive normalized log-linear distribution. Its graph is
exactly syntactic co-occurrence, and its grounding potentials give a Gibbs factorization.

The predicate vocabulary is finite, constants name the entire nonempty domain distinctly,
and there are no positive-arity function symbols. `hfree` fixes an ordering of exactly the
free variables: groundings are all tuples, including repeated values and the unique empty
tuple for a closed formula. Quantifiers use the same domain. Grounding factors remain indexed
individually even when their supports coincide; normalization may use the empty clique.

## Sources

- Richardson and Domingos, *Markov Logic Networks*, Machine Learning 62 (2006), Definition 4.1; Kuželka, *Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers*, JAIR 70 (2021), §2.4.1, Eq. (1), doi:10.1613/jair.1.12320; Van den Broeck et al., *Lifted probabilistic inference by first-order knowledge compilation*, IJCAI 2011, §3.1, doi:10.5591/978-1-57735-516-8/IJCAI11-363.
