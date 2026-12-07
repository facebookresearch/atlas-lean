# Downward Löwenheim–Skolem theorem

Let $L$ be a first-order language with countably many symbols and $T$ an $L$-theory. If $T$ has an infinite model, then $T$ has a countably infinite model. The countability of the language is needed: a language with uncountably many constants, with axioms saying that distinct constants denote distinct elements, has an infinite model and no countable one. Consequently no set of first-order sentences in a countable language is satisfied exactly by its uncountable models.

## Formalization

The linked Lean theorem treats infinite input models whose carriers are in `Type 0`; the language symbols need only be countable and may live in higher universes.

## Sources

- The Open Logic Project, *The Open Logic Text*, complete build, release 2e19d09 (2026), Section 23.11 and the statement in Section 39.1 that a set of sentences with an infinite model has a denumerable model, <https://builds.openlogicproject.org/open-logic-complete.pdf>
- T. Skolem, "Logisch-kombinatorische Untersuchungen über die Erfüllbarkeit oder Beweisbarkeit mathematischer Sätze nebst einem Theoreme über dichte Mengen", *Skrifter utgit av Videnskapsselskapet i Kristiania* 4, 1920
