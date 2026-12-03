# Realizable fairness preserves linear-time safety

In a transition system with no terminal states, restricting to fair initial paths leaves every linear-time safety judgment unchanged if every reachable state admits a fair continuation for the stated LTL fairness assumption.

## Idea

Fairness can rule out a run that postpones progress forever. It cannot repair a finite bad prefix when that very prefix still has a fair continuation. The continuation condition is essential: declaring every run unfair would make every universal specification vacuously true.

## Statements

- [Realizable fairness preserves linear-time safety](realizable-safety.md)
- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)
- [Fair LTL satisfaction reduces to ordinary LTL implication](reduction.md)
