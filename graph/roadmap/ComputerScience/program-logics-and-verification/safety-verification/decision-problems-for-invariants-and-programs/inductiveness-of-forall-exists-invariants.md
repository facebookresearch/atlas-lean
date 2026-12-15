# Checking inductiveness of universal-existential invariants is undecidable

Whether a first-order invariant with a universal-existential quantifier prefix is preserved by a transition relation written in effectively propositional logic is undecidable, both over finite structures and over all structures.

**Setting (Feldman, Padon, Immerman, Sagiv and Shoham).** Fix a vocabulary $\Sigma$ of relation and constant symbols, with no function symbols, and a primed copy $\Sigma'$ for post-states. $\forall^*\exists^*(\Sigma)$ is the class of first-order sentences over $\Sigma$ of the form $\forall \vec{x}\, \exists \vec{y}\; \alpha$ with $\alpha$ quantifier-free; $\mathrm{EPR}$ is the class of sentences of the form $\exists \vec{x}\, \forall \vec{y}\; \alpha$ over $\Sigma \uplus \Sigma'$. A sentence $I$ over $\Sigma$ is *inductive* for a transition relation $\delta$ over $\Sigma \uplus \Sigma'$ if

$$
I \wedge \delta \rightarrow I'
$$

is valid, where $I'$ is $I$ with every symbol replaced by its primed copy; validity is taken either over finite structures or over general (finite and infinite) structures.

**Theorem (Feldman, Padon, Immerman, Sagiv and Shoham).**

1. It is undecidable, given $I \in \forall^*\exists^*(\Sigma)$ and $\delta \in \mathrm{EPR}$, whether $I$ is inductive for $\delta$ over finite structures.
2. It is undecidable, given $I \in \forall^*\exists^*(\Sigma)$ and $\delta \in \mathrm{EPR}$, whether $I$ is inductive for $\delta$ over general structures.

For universal invariants the check reduces to unsatisfiability of an EPR sentence and is decidable.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Halting tilings reduce to non-inductiveness of a universal-existential invariant over finite structures](halting-tilings-reduce-to-non-inductiveness-over-finite-structures.md)
- [Infinite lower-triangular tilings reduce to non-inductiveness of a universal-existential invariant over general structures](lower-triangular-tilings-reduce-to-non-inductiveness-over-general-structures.md)

## Expansion

- Prove that it is undecidable whether a halting-tiling problem has a solution (used without proof in Feldman, Padon, Immerman, Sagiv and Shoham, Appendix A.1, citing Immerman, Rabinovich, Reps, Sagiv and Yorsh). From a Turing machine one computes such a problem, whose tiles encode the machine's run on a finite rectangle, so that a solution exists exactly when the machine halts on the empty input. Over finite structures the invariant is therefore inductive exactly when the machine does not halt.
- Prove that it is undecidable whether a lower-triangular infinite-tiling problem has a solution (stated without proof in Feldman, Padon, Immerman, Sagiv and Shoham, Appendix A.2). Here the problem computed from a Turing machine has a solution exactly when the machine does not halt on the empty input, so over general structures the invariant is inductive exactly when it halts. The two directions mirror Trakhtenbrot's theorem.

## Sources

- Yotam M. Y. Feldman, Oded Padon, Neil Immerman, Mooly Sagiv and Sharon Shoham, *Bounded Quantifier Instantiation for Checking Inductive Invariants*, Logical Methods in Computer Science 15(3), 2019, https://doi.org/10.23638/LMCS-15(3:18)2019; the definitions of inductiveness and of the $\forall^*\exists^*$ and EPR classes, and the two undecidability theorems for inductiveness over finite structures and over general structures, read in arXiv:1710.08668v3. Locators in arXiv:1710.08668v3: Theorems A.1 and A.3.
