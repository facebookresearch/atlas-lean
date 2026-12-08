# Statement refuted

Claimed not to hold (unrefereed): Negative answer, machine-checked. The pinned Lean file proves theorem `finite`:
for every f : N -> N and k>0 there is a colouring c : Z -> Fin k such that every strictly
increasing a : N -> Z with a n < f n infinitely often hits every colour as a sum over a NONEMPTY
finite index set. Our Statement allows f : N -> Z. Given f, put f' = toNat o f; then a n < f n
implies a n < f' n, so the infinitely-often set only grows, and `finite f' k` refutes Statement
for that k and f. Our 'miss' quantifies over nonempty S only, exactly what `finite` supplies.
The file has no sorry; its axioms were not re-run locally. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: plby/lean-proofs
Erdos948.lean at 8822f7d: theorems countable (L790), finite (L856), not_erdos_948 (L971),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos948.lean;
Erdos Problems #948, https://www.erdosproblems.com/948. Moved from
`OpenConjectures/Combinatorics/ErdosProblem948`.
