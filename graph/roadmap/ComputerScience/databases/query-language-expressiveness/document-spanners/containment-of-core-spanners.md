# Containment of core spanners is not semi-decidable

No algorithm semi-decides whether one core spanner representation defines a spanner contained in another's, even for representations that use only regex formulas, projection and string-equality selection.

**Theorem.** Over a fixed alphabet with at least two letters, the containment problem for [core spanner representations](core-spanners.md) (given $\rho_1, \rho_2$, does $[\![\rho_1]\!]\,(w) \subseteq [\![\rho_2]\!]\,(w)$ hold for every word $w$?) is not semi-decidable, even when both inputs are restricted to $\mathrm{RGX}^{\{\pi, \zeta^{=}\}}$. It is co-semi-decidable.

## Depends on

- [Core spanners](core-spanners.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on


- [Language recognized by a document spanner](spanner-recognized-language.md)
- [Erasing pattern languages admit polynomial-time spanner encodings](patterns-to-equality-spanners.md)
- [Containment after Boolean projection is language inclusion](boolean-projection-containment.md)

## Expansion

The lower bound starts from inclusion of erasing pattern languages, $L(\alpha)\subseteq L(\beta)$. Distinguish the varying-alphabet undecidability result of Jiang, Salomaa, Salomaa and Yu, the undecidability result of Freydenberger and Reidenbach for each fixed finite alphabet with at least two letters, and the bounded-variable result of Bremer and Freydenberger, whose hard instances bound even the total number of variable occurrences. The varying-alphabet result alone does not supply the fixed-alphabet premise. The fixed-alphabet and bounded-occurrence undecidability results remain separate prerequisites.

Pattern-language inclusion is co-semi-decidable: enumerate the terminal words $w$ and test both memberships until a word in $L(\alpha)\setminus L(\beta)$ appears. Section 4.1 cites decidability of pattern membership via its NP-completeness. Directly, for a given $w$ it suffices to try assignments of terminal words of length at most $|w|$ to the finitely many variables that occur in the pattern, since any longer replacement would make the resulting word longer than $w$. The same search works under the occurrence bound. For each restriction with an undecidability theorem, this co-semi-decision procedure rules out semi-decidability: running both recognizers in parallel would decide inclusion.

[The pattern encoding](patterns-to-equality-spanners.md) translates each pattern to a functional regex formula with string-equality selections that recognizes the same language. Every successful match gives a substitution because captures for occurrences of the same variable have equal contents; conversely, a substitution supplies a match by splitting the word at the pattern positions. [The Boolean projection criterion](boolean-projection-containment.md) then gives containment of $\pi_{\varnothing}\rho_\alpha$ in $\pi_{\varnothing}\rho_\beta$ exactly when $L(\alpha)\subseteq L(\beta)$. This computable reduction transfers non-semi-decidability. With the bounded-occurrence premise, one capture per occurrence gives a uniform bound on the number of distinct span variables appearing in each representation, not merely on the output schema after projection. This is the restricted lower bound discussed after Theorem 47.

For the co-semi-decidability clause of spanner containment, enumerate all words over the fixed alphabet. On each word, enumerate the finite candidate span tuples for each representation's output variables and test membership using decidable core-spanner evaluation (ICDT 2016, Theorem 42). Compare the two resulting finite relations and halt exactly when a tuple occurs in the first but not the second.

The discussion after Theorem 47 identifies decidability of erasing pattern-language equivalence as open. The Boolean encoding preserves equality as well as inclusion: applying the criterion in both directions shows that undecidability of pattern-language equivalence would imply undecidability of equivalence for $\mathrm{RGX}^{\{\pi,\zeta^{=}\}}$ representations.

## Sources


- Dominik D. Freydenberger and Mario Holldack, "Document spanners: from expressive power to decision problems", *Theory of Computing Systems* 62(4), 854–898, 2018, <https://doi.org/10.1007/s00224-017-9770-0>; read as the open-access publisher version, <https://link.springer.com/content/pdf/10.1007/s00224-017-9770-0.pdf>: Theorem 4.7 and its proof, using Theorem 3.3 (patterns as core spanners).
- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), LIPIcs 48, article 17, doi:10.4230/LIPIcs.ICDT.2016.17, Section 4.1, p. 17:13 (pattern membership and Theorem 42), and Section 4.2, p. 17:14 (Theorem 47 and the bounded-variable and equivalence remarks).

