# Büchi acceptance for lossy counter machines is Σ⁰₁-complete

Whether a lossy counter machine has a run from a given configuration that visits a given location infinitely often is $\Sigma^0_1$-complete, and so is the equivalent question whether it has a reachable loop through that location; for reliable Minsky machines the Büchi problem is $\Sigma^1_1$-complete.

**Problems (Schnoebelen).** For a lossy counter machine $M$, a configuration $\sigma_0$ and a location $\ell$:

- *Büchi:* is there a run starting from $\sigma_0$ that visits $\ell$ infinitely many times?
- *Looping on location:* is there a looping run on $\ell$, that is, $\sigma_0 \to^\ast \langle \ell, \vec{a} \rangle \to^+ \langle \ell, \vec{a} \rangle$ for some counter values $\vec{a}$?

**Theorem (Schnoebelen).** Büchi and looping on location are $\Sigma^0_1$-complete for lossy counter machines.

The two problems coincide: by Dickson's lemma an infinite run visiting $\ell$ infinitely often passes through $\langle \ell, \vec{a}_i \rangle$ and later $\langle \ell, \vec{a}_j \rangle$ with $\vec{a}_i \le \vec{a}_j$, and monotonicity of lossy steps turns this into a loop on $\ell$. A loop is a finite witness, which gives membership in $\Sigma^0_1$; unlike termination, the absence of Büchi runs has no finite witness, so the argument used for termination does not apply; undecidability follows from the reduction below (Corollary 7.4).

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [Σ_n sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Reliable Minsky acceptance reduces to lossy Büchi acceptance](minsky-acceptance-to-lossy-buchi.md)

## Expansion

The remaining prerequisite is that reliable Minsky acceptance from zero counters is $\Sigma^0_1$-complete under computable many-one reductions. More precisely, the input consists of a finite Minsky machine and two designated locations $\ell_{\mathrm{init}}$ and $\ell_{\mathrm{end}}$; acceptance means that a finite reliable run from $\ell_{\mathrm{init}}$ with all counters zero reaches $\ell_{\mathrm{end}}$, with no constraint on the final counter values. Finite runs give an effective enumeration of positive instances. For hardness, establish an effective transformation from halting instances to this zero-initialized acceptance problem that preserves both positive and negative answers.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, <https://doi.org/10.1007/978-3-642-15349-5_4>; Section 5 (problem definitions, Lemma 5.1 and Theorem 5.2) and Section 7.3 (Proposition 7.3 and Corollary 7.4), read in the open-access copy at <http://www.lsv.fr/Publis/PAPERS/PDF/phs-rp10.pdf>.
