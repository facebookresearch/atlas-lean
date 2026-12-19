# Undecidability in finitary RML

The language is the finitary call-by-value calculus of Cotton-Barratt, Hopkins, Murawski and Ong: Reduced ML with integer references and the additional `mkvar` constructor for building a reference from read and write methods.

A context testing a program of type $(\mathsf{unit}\to\mathsf{unit})\to\mathsf{unit}\to\mathsf{unit}$ can supply a callback, keep the function it gets back, and call that function later. Cotton-Barratt, Hopkins, Murawski and Ong use these interactions to represent a finite-state machine with an unbounded store. The Q-machines considered below start in an addition state. The comparison in the authors' reduction is with a function that diverges on its first application: a halting run is witnessed by a context distinguishing the two terms. The observation is termination, not the value of a reference or the number of calls.

## The language and its observations

- [Order and arity of finitary RML types](order-and-arity.md)
- [Typed terms of finitary RML](typed-terms.md)
- [Observational equivalence in finitary RML](observational-equivalence.md)
- [Complete plays of a call-by-value strategy](complete-plays.md)
- [Observational approximation by inclusion of nonempty complete plays](complete-play-inclusion.md)
- [Complete plays characterize RML observational equivalence](full-abstraction.md)

## The machine and the reduction

- [Q-stores and their two operations](q-store.md)
- [Access to every entry forces first-in, first-out behavior](complete-access.md)
- [Halting runs of Q-machines](q-machine-halting.md)
- [Undecidability of Q-machine halting](undecidable-halting.md)
- [Encoding Q-machine halting by a callback in finitary RML](q-machine-encoding.md)
- [Undecidable equivalence at the callback type](callback-type.md)

In Appendix C.1 of their extended version, the authors associate each addition to the store with a block of moves. A fetch revisits the block for the symbol to be read and an earlier block for the entry to be marked. In a finishing phase, the blocks are visited in reverse order to check that every entry was accessed. The comparison term is $\lambda f.\,\Omega$, where $\Omega$ diverges: the function itself is already a value.

## Related type sequents

Cotton-Barratt et al. state in Theorem 4 that equivalence of closed terms is undecidable at every second-order type of arity at least two with a first-order argument other than the last. They also report undecidability at every third-order type and every second-order type with at least two first-order arguments. Section 5 relates the two sides of a type sequent: for closed $M,N:\theta$, testing $M$ against $N$ is equivalent to testing $f\,M$ against $f\,N$ at result type $\mathsf{unit}$ with $f:\theta\to\mathsf{unit}$ free.

Theorem 5 concerns a different extension: adding recursive functions of type $(\mathsf{unit}\to\mathsf{unit})\to\mathsf{unit}$ to the otherwise decidable O-strict fragment. Its argument uses Queue programs, not the Q-store encoding above. The decidability results in Sections 3 and 4 instead represent complete plays by weak nested data class memory automata.

## Sources

- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), FoSSaCS 2015, pp. 249–263, Sections 1–5, especially Theorems 1, 4 and 5. [Extended version, Appendix C.1–C.2](https://arxiv.org/pdf/1501.04511v1).
- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), pp. 315–349, Section 6 (Q-stores and the earlier reduction with two callback arguments).
