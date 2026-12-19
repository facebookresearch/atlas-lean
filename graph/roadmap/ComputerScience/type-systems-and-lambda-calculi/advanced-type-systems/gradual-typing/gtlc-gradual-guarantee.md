# The gradual guarantee for the GTLC

The target is the following statement for the gradually typed λ-calculus (GTLC). Suppose $e\sqsubseteq e'$ and $\vdash e:T$. Here $e$ is the **more** precise term. Evaluation uses cast insertion, and the comparison of values uses precision in the labelled cast calculus.

1. **Static.** There is a type $T'$ with $\vdash e':T'$ and $T\sqsubseteq T'$.
2. **Toward less precision.** If $e\Downarrow v$ then $e'\Downarrow v'$ for some value $v'$ with $v\sqsubseteq v'$. If $e\Uparrow$ then $e'\Uparrow$.
3. **Toward more precision.** If $e'\Downarrow v'$ then either $e\Downarrow v$ for some value $v$ with $v\sqsubseteq v'$, or $e\Downarrow\mathrm{blame}_T\,\ell$ for some label $\ell$. If $e'\Uparrow$ then either $e\Uparrow$ or $e\Downarrow\mathrm{blame}_T\,\ell$ for some label $\ell$.

Removing type annotations therefore preserves typability, termination with a value (the two values related by precision) and divergence, though a trapped cast error of the more precise program may disappear; and adding annotations to a well-typed program, if the result is still well typed, can change its behaviour only by introducing trapped cast errors (adding an annotation can also make the program ill typed).

For a different calculus with only ground injections and projections, see [The gradual guarantee for closed cast terms](injections-and-projections/closed-term-guarantee.md).

## Depends on

- [Precision of gradual types and terms](precision-of-gradual-types-and-terms.md)
- [The cast calculus and cast insertion](cast-calculus-and-cast-insertion.md)
- [The gradually typed λ-calculus](the-gradually-typed-lambda-calculus.md)

## Proof depends on

- [Cast insertion preserves precision](cast-insertion-preserves-precision.md)
- [Simulation of more precise programs](simulation-of-more-precise-programs.md)
- [Catch-up to a value on the left](catchup-to-value-on-the-left.md)
- [Type safety of the GTLC](type-safety-of-the-gtlc.md): a well-typed program evaluates to a value, to blame or diverges
- Determinism of reduction in the labelled cast calculus.

## Expansion

- Establish that for closed, well-typed terms $f_1\sqsubseteq f_1'$ of the labelled cast calculus, an infinite reduction of $f_1$ entails an infinite reduction of $f_1'$, for example by giving a simulation in which no infinite tail is matched by zero steps (proof prerequisite for the divergence clause of part 2 and the first clause of part 3).

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [*Refined Criteria for Gradual Typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf), SNAPL 2015, LIPIcs 32, §4.3, Fig. 6 and Theorem 5, pp. 283–284 (precision and the three parts of the target); §6, Fig. 9, Lemmas 6–11 and the paragraph after Lemma 11, pp. 287–289 (cast precision, simulation and the argument for the dynamic clauses).
- J. G. Siek, [*Gradual Guarantee via Step-Indexed Logical Relations in Agda*](https://arxiv.org/pdf/2412.03125v1), EPTCS 413 (2024), pp. 27–42, doi:10.4204/EPTCS.413.3 (published version, read in the EPTCS copy on arXiv), §2, p. 28 and §7, pp. 40–41 (the separate cast calculus and its guarantee).
