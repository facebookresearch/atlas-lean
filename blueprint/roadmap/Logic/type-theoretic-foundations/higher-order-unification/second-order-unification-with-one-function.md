# Second-order unification with one function variable occurring at most twice is undecidable

Second-order unification remains undecidable for problems in which a single function variable occurs, at most twice, when first-order (individual) variables may also occur.

**Theorem (Ganzinger, Jacquemard and Veanes).** [Second-order unification](second-order-unification-problems.md), with syntactic equality, is undecidable for problems in which exactly one function variable occurs, and it occurs at most twice: no algorithm decides whether such a problem has a unifier.

Their proof establishes this for single equations over one fixed finite signature: the symbols of a fixed ground rewrite system, a further function symbol, a binary symbol and a constant. In these equations the function variable occurs exactly twice and exactly eight individual variables occur. The theorem as its authors state it gives no bound on the number of individual variables. Cerna and Parsert list the result as "one second-order variable with at least eight first-order variables".

The individual variables cannot be dropped. The authors remark, citing Levy and Veanes, that with only one function variable, occurring at most twice, and no individual variables, second-order unification reduces to ground reachability and is decidable. With one function variable occurring arbitrarily often and no individual variables, associative second-order unification is undecidable (Cerna and Parsert). Some symbol of arity at least two is needed for any undecidable fragment, since second-order unification over unary function symbols only is decidable (Farmer).

This fragment differs from [simple second-order unification with one second-order variable](simple-unification-with-one-function-variable.md) (Levy and Veanes, Corollary 16(a)). There the second-order variable may occur up to five times but all arguments of variables are ground; here it occurs at most twice. An argument contains individual variables in the proof’s constructed equations, not as a requirement on every input.

## Depends on

- [Second-order unification problems](second-order-unification-problems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Rigid reachability is undecidable](rigid-reachability-is-undecidable.md)
- [One second-order equation for a rigid reachability constraint](second-order-equation-encoding-a-rigid-constraint.md)

## Expansion

Theorem 2 of the source follows from its Lemmas 1, 4 and 5. Lemmas 1 and 4 make the solvability of the [rigid reachability constraints](rigid-reachability-problems.md) $(R_u, s_{t_{id}}, t)$ undecidable in $t_{id}$, which is the content of Theorem 1. Lemma 5 turns each constraint, computably, into one second-order equation with one function variable occurring twice. So a decision procedure for these second-order problems would decide the constraints. Levy and Veanes describe the argument as using an analogue of their Lemma 2, which is not directly applicable to these constraints (Section 4, paragraph after Corollary 7; Section 7, item 11). They also note that solvability of a single equation of the form in their Lemma 2 is already undecidable by this result (end of Section 6).

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, "Rigid reachability", in *Advances in Computing Science (ASIAN 98)*, Lecture Notes in Computer Science 1538, Springer, 1998, pp. 4–21, doi:10.1007/3-540-49366-2_2; read in the authors' copy at <https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf>, whose numbering is used here: Section 1 (the second-order consequence), Section 2 (second-order languages, substitutions and unifiers), Section 3 (Lemma 1, Theorem 1) and Section 4 (the language with eight first-order variables, equation (6), Lemma 5, Theorem 2 and the remark after it). A journal version, "Rigid reachability, the non-symmetric form of rigid E-unification", *International Journal of Foundations of Computer Science* 11:3–27, 2000, doi:10.1142/S012905410000003X, was not read here.
- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877); read in the authors' copy at <https://www.iiia.csic.es/~levy/papers/sou.pdf>, whose numbering is used here: the paragraph after Corollary 7 in Section 4, the end of Section 6, and items 3 and 11 of Section 7.
- D. M. Cerna and J. Parsert, "One is all you need: Associative Second-order Unification without First-order Variables", *Logical Methods in Computer Science* 22(2), paper 3, 2026, doi:10.46298/lmcs-22(2:3)2026; [journal PDF](https://lmcs.episciences.org/17994/pdf): Section 1, the list of undecidable fragments of second-order unification, and Theorem 4.12.
