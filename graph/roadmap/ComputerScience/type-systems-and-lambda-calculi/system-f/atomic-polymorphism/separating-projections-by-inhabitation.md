# Testing two projections by Boolean and numeral observations

Let $A$ be a type of atomic System F extended by an atomic type constant $\clubsuit$ and a term constant $\star:\clubsuit$. Let $B$ be its universal closure, binding all free type variables in a fixed order. For a fresh type variable $X$, let $B_X$ replace $\clubsuit$ in $B$ by $X$, avoiding capture.

In atomic System F **without** the constants, form the closed type and two closed terms

$$
\begin{aligned}
H_A &= \forall X.\,X\to B_X\to X\to X,\\
p_A &= \Lambda X.\,\lambda x:X.\,\lambda a:B_X.\,\lambda y:X.\,x,\\
q_A &= \Lambda X.\,\lambda x:X.\,\lambda a:B_X.\,\lambda y:X.\,y.
\end{aligned}
$$

The map $A\mapsto(H_A,p_A,q_A)$ is computable. For each $O\in\{\mathsf{Bool},\mathsf{Nat}\}$ separately, the following are equivalent:

- $A$ has an inhabitant in the extended calculus with no term assumptions.
- There is a test $h:H_A\vdash_{\mathrm{at}} C[h]:O$ in the calculus without constants for which $C[p_A]$ and $C[q_A]$ are not $\beta\eta$-convertible.

## Depends on

- [Typing in atomic System F](atomic-system-f.md)
- [Inhabitation with a constant](inhabitation-with-a-constant.md)
- [Boolean and numeral observations](observations.md)
- [Mapping reductions by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Strong normalization of System F](../../normalization-and-logical-relations/strong-normalization-of-system-f.md)
- [Preservation under full reduction](../full-reduction-and-subject-reduction-for-pure-sy/preservation.md)
- [Church–Rosser theorem for untyped beta-eta reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-eta-confluence-and-church-rosser.md)

## Expansion

Check the atomic instantiation rule and observation conventions against the cited definitions. Separate the normal forms in the two test environments, including the iterator in the numeral test.

## Sources

- Paolo Pistone and Luca Tranchini, *What's Decidable About (Atomic) Polymorphism?*, FSCD 2021, LIPIcs 195, §2, pp. 27:4–27:5, §5, Notation 10 and Definition 11, p. 27:10, and §6, p. 27:13, for the calculus, observations and constants.

The projection construction and the equivalences above are derived here.
