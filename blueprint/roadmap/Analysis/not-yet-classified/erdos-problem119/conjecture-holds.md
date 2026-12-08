# Conjecture holds

Parts i-ii hold as published; part iii is claimed (unrefereed). (i) Wagner 1980: limsup M_n=inf. (ii) Beck 1991:
max_{n<=N} M_n > N^c, which forces M_n > n^c for infinitely many n. (iii) Korsky (with GPT-5.6
Pro) claimed to prove sum_{k<=N} M_k >> N^{5/4}/sqrt(log N) (later N^{3/2}); erdosproblems.com marks the
proof accepted as correct and upstream FormalConjectures marks all three parts solved with Lean
proofs. Statement is identical to upstream (0-indexed, sum over range n, harmless). Part (iii)
evidence is a site-accepted proof plus a third-party Lean proof, not a refereed paper. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- Erdos Problems #119 (edited 2026-09-08), https://www.erdosproblems.com/119; Erdos Problems #119 proof claims, https://www.erdosproblems.com/forum/thread/119/proof-claims; google-deepmind/formal-conjectures erdos_119.parts.i/ii/iii, https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/119.lean; J. Beck, The modulus of polynomials with zeros on the unit circle: a problem of Erdos, Annals of Math. (1991) 609-651, https://www.erdosproblems.com/latex/119. Moved from `OpenConjectures/Analysis/ErdosProblem119`.
