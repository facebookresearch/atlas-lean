# Evaluation algebra (algebraic dynamic programming)

A `Σ`-evaluation algebra with answer
values `Ans` interprets each function symbol `f` of the signature `Σ` as a function `interp f` of
its terminal arguments and of its answer arguments, each given as a list in argument order, and
carries an objective function `h` from lists of answers to lists of answers.

## Sources

- P. Steffen and R. Giegerich, *Versatile and declarative dynamic programming using pair algebras*, BMC Bioinformatics 6 (2005), 224, sections "Scoring" and "Objective".
