# Contextual equivalence in atomic System F is undecidable

Fix an [observation type](observations.md) $O$, either $\mathsf{Bool}$ or $\mathsf{Nat}$.
An input consists of a type $A$ and two closed terms $t,u$ of type $A$ in
[atomic System F](atomic-system-f.md). The question is whether every atomic System F
context testing $A$ at $O$ gives $\beta\eta$-convertible results on $t$ and $u$.

**Theorem (Pistone and Tranchini).** For each of the two choices of $O$, no algorithm
decides $t\simeq_O u:A$ on all such inputs.

## Depends on

- [Typing in atomic System F](atomic-system-f.md)
- [Boolean and numeral observations in atomic System F](observations.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)
- [Definable connectives and data types in System F](../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md)
- [Church numerals](../church-encodings-in-pure-system-f/nat-ty.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Restricted dyadic sequents for type inhabitation](dyadic-sequents.md)
- [Inhabitation in atomic System F with a constant](inhabitation-with-a-constant.md)
- [Polymorphic identity type](../relational-parametricity-for-pure-system-f/poly-id-type.md)
- [Strong normalization of System F](../../normalization-and-logical-relations/strong-normalization-of-system-f.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

The following proof prerequisites still need separate treatment. Section and result
numbers refer to the proceedings unless marked otherwise.

1. **Dyadic provability.** Establish undecidability for the exact three forms of assumption
   and the fixed goal in the [restricted sequents](dyadic-sequents.md) (§3, p. 27:6).
2. **Dyadic embedding.** Specify a single effective translation, including its variable
   conditions and the treatment of each predicate arity. Check preservation into atomic
   System F and reflection from full System F for the translated goal (§3, Proposition 1
   and Theorem 2).
3. **Extended inhabitation.** Establish undecidability with an empty term environment and
   [the two constants](inhabitation-with-a-constant.md) (§6, p. 27:13). Distinguish this
   problem from both Corollary 3 for ordinary atomic System F and
   [empty-environment inhabitation in unrestricted System F](../curry-style-system-f/empty-environment-inhabitation.md).
4. **Boolean separation.** Specify the computable pair of closed terms in the system
   without constants. Check that an extended type is inhabited exactly when a Boolean
   context distinguishes the pair (§6, Figure 3, Lemmas 20–21 and Proposition 22).
5. **Numeral separation.** Supply the corresponding reduction to *inequivalence* under
   numeral observations, including the normal contexts for the iterator and its initial
   value. Proposition 22 concerns only Booleans. For numerals, §6, p. 27:13 points to
   the extended version, Appendix C (family $G_5$, Lemmas C.1–C.2 and Proposition C.3).

## Remarks

The source's claims beyond the statement above.

Pistone and Tranchini state undecidability of inhabitation for ordinary atomic System F
in Corollary 3. They caution that disjunction is not faithfully definable in this
system (Remark 5).

They distinguish the two tests in atomic System F: the equality
predicate on Church numerals is not typable there. In full System F the two
equivalences coincide (§5, following Definition 11).

For closed terms representing numerical functions, of type
$\mathsf{Nat}\to\cdots\to\mathsf{Nat}\to\mathsf{Nat}$, the authors report that
equivalence under numeral observations is decidable in atomic System F but
undecidable in ML and System $\mathrm F_1$ (Proposition 19). They also give
decidability of type checking and typability with a given environment for
Curry-style atomic System F (Theorem 8 and Corollary 9).

## Sources

- Paolo Pistone and Luca Tranchini, [What's Decidable About (Atomic) Polymorphism?](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.27/LIPIcs.FSCD.2021.27.pdf), FSCD 2021, LIPIcs 195, §1, p. 27:2 (decision problems); §3, pp. 27:6–27:7 (restricted sequents, Proposition 1, Theorem 2, Corollary 3 and Remark 5); §4, p. 27:9, Theorem 8 and Corollary 9; §5, Notation 10, Definition 11 and Proposition 19; §6, pp. 27:13–27:15, especially Theorem 23 (both observation types).
- Paolo Pistone and Luca Tranchini, [What's Decidable about (Atomic) Polymorphism? (Extended Version)](https://arxiv.org/abs/2105.00748v1), arXiv:2105.00748v1, 2021, §1, p. 2 (decision problems); §3, Corollary 3.1 and Remark 3.2; §4, Theorem 4.2 and Corollary 4.1; §5, Definition 5.1 and Proposition 5.6; §6, pp. 11–12, Proposition 6.3 and Theorem 6.4; Appendix C, pp. 23–24, Lemmas C.1–C.2, Proposition C.3 and Theorem C.4 (numeral observations).
- For dyadic provability, Pistone and Tranchini cite M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Elsevier, 2006, in the proceedings on p. 27:6 after (iii) ([57], Theorem 8.8.2) (not read; unverified).
- For reflection, Pistone and Tranchini credit M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, Elsevier, 2006, on p. 27:7 of the proceedings, Theorem 2 ([57], Theorem 11.6.14) (not read; unverified).
