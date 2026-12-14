# Christensen–Hüttel–Stirling: bisimilarity of BPA is decidable

Dropping the normedness assumption does not destroy decidability: bisimilarity of all context-free processes is decidable by combining two complementary semi-decision procedures.

**Theorem (Christensen, Hüttel and Stirling, 1995).** Strong bisimilarity is decidable for all BPA processes, that is, for all processes given by a finite set of guarded productions over sequential composition and choice, without assuming that the variables are normed. The proof combines a semi-decision procedure for bisimilarity, which searches for a finite self-bisimulation (a finite relation whose congruence closure is a bisimulation), with a semi-decision procedure for non-bisimilarity, which searches the finitely branching transition trees for a distinguishing finite depth; since every pair is either bisimilar or not, running both procedures in parallel decides the question.

## Expansion

A formalization needs BPA processes, bisimilarity, the notion of a self-bisimulation and the soundness theorem stating that the congruence closure of a self-bisimulation is a bisimulation. The completeness of the search requires that bisimilar processes always admit a finite self-bisimulation, which is proved by a decomposition argument on the structure of the processes.

The non-bisimilarity side needs image finiteness of the transition relation, so that inequivalence is witnessed at a finite depth of the approximation hierarchy.

Key unstated prerequisites needed before this node is ready for formalization:

- Self-bisimulations and the theorem that their congruence closure is a bisimulation.
- Existence of a finite self-bisimulation for every bisimilar pair of BPA processes.
- Image finiteness and the approximation hierarchy used to refute bisimilarity at finite depth.

## Depends on

- [Complete axiomatization of strong bisimilarity for finite CCS](../../process-algebra-laws/complete-axiomatization-of-strong-bisimilarity.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](../to-hom-weak-bisimilarity.md)
- [Complete axiomatization of strong bisimilarity for finite CCS](../../process-algebra-laws/complete-axiomatization-of-strong-bisimilarity.md)
- [Existential abstraction of a labelled transition system](../../existential-abstraction-of-labelled-transition-s/exists-abs.md)

## Sources

- S. Christensen, H. Hüttel and C. Stirling, Bisimulation equivalence is decidable for all context-free processes, Information and Computation 121(2) (1995), 143–148, [https://doi.org/10.1006/inco.1995.1129](https://doi.org/10.1006/inco.1995.1129) (main theorem).
