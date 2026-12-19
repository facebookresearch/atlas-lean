# Observational equivalence in finitary RML

Let $\Gamma\vdash M:\theta$ and $\Gamma\vdash N:\theta$ be terms of the call-by-value language finitary RML. For a closed term $P$, write $P\Downarrow$ if evaluation from the empty store gives a value and a final store. The terms $M$ and $N$ are **observationally equivalent**, written $\Gamma\vdash M\cong N:\theta$, if for every program context $C[-]$ that closes both terms and gives both pluggings type $\mathsf{unit}$,

$$
 C[M]\Downarrow\quad\Longleftrightarrow\quad C[N]\Downarrow.
$$

The context can bind the variables in $\Gamma$; it is the two programs being run, not necessarily the terms being compared, that must be closed.

## Depends on

- [Typed terms of finitary RML](typed-terms.md)

## Proof depends on

None (definition).

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, Section 2, p. 252, immediately after Figure 2.
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 2, the big-step semantics and definition of observational equivalence.
