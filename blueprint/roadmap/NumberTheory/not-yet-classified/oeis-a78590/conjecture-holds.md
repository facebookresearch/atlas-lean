# Conjecture holds

Resolved true: The OEIS question 'Are all terms integers?' (data lists a(1..6) only) has answer
no: a(5) = 171 does not divide 2^a(6) + 1. Direct computation gives 2^a(6) + 1 ≡ 9 (mod 171),
divisible by 9 but not by 19. The Lean target is the negation ('not for all n >= 3, a(n-2) |
2^a(n-1) + 1'), witnessed at n = 7, so polarity is right: the target holds. A public sorry-free
Lean proof (seventh_step_fails) exists, and formal-conjectures tags it research solved. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- OEIS A078590 (B. Cloitre, 2002), https://oeis.org/A078590; public Lean proof, theorems seventh_step_fails and current_formal_conjectures_target_false, https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L55-L61; formal-conjectures OEIS/78590.lean, https://github.com/google-deepmind/formal-conjectures/blob/1bb238f2be65a7d796fb29a15f1c89f764062515/FormalConjectures/OEIS/78590.lean. Moved from `OpenConjectures/NumberTheory/OeisA78590`.
