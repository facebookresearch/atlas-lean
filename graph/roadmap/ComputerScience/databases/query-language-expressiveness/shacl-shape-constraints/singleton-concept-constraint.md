# A concept and its singleton membership constraint are consistent together

Let $C$ be a concept expression in Schmidt-Schauß's description logic with role-value maps, allowing also union, existential value restriction and complement. The concept is **consistent** if some interpretation gives it a nonempty extension. A system of constraints is consistent if some interpretation together with an assignment of its element variables satisfies each constraint. In particular, an element variable $x$ assigned the value $a$ satisfies $x\in C$ exactly when $a$ lies in the extension of $C$.

Then $C$ is consistent if and only if the singleton constraint system $\{x\in C\}$ is consistent.

## Depends on

- [Role-value maps, concepts and their interpretations](role-value-map-subsumption.md)

## Proof depends on

None beyond the two definitions of consistency.

## Sources

- M. Schmidt-Schauß, “Subsumption in KL-ONE is Undecidable”, in [*Proceedings of KR ’89*](https://kr.org/proceedings/KR-1989-proceedings-scanned.pdf#page=445), Morgan Kaufmann, 1989, §2, pp. 423–424 (the extended language and concept consistency), and §3, p. 425, Lemma 3.1 (consistency of the singleton constraint).
