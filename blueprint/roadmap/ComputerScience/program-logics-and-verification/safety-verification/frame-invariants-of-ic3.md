# Frame invariants of IC3

Let $(I, T)$ be a finite labelled transition system, with transition images over all labels, and $P$ a set of safe states. Assume $I \subseteq P$ and $\mathrm{Img}_T(I) \subseteq P$; IC3 first checks both and reports a counterexample of length $0$ (some state in $I$ outside $P$) or length $1$ (some state in $\mathrm{Img}_T(I)$ outside $P$) if either fails. IC3 then maintains a sequence of state sets (frames) $F_0, \dots, F_k$, and each of its rules (strengthening $F_1, \dots, F_i$ by a clause $c$ blocking a predecessor of a bad state with $I \subseteq c$ and $\mathrm{Img}_T(F_{i-1} \cap c) \subseteq c$, propagating $c$ from $F_i$ to $F_{i+1}$ when $F_i \subseteq c$ and $\mathrm{Img}_T(F_i) \subseteq c$, and adding a new frame with $F_{k+1} = P$ when $F_k \subseteq P$ and $\mathrm{Img}_T(F_k) \subseteq P$) preserves the invariants: $F_0 = I$; $F_i \subseteq F_{i+1}$ for $i < k$; $F_i \subseteq P$ for $i < k$; and $\mathrm{Img}_T(F_i) \subseteq F_{i+1}$ for $i < k$. If $F_i = F_{i+1}$ for some $i < k$, then $F_i$ is an inductive invariant contained in $P$, so every reachable state is safe.

## Expansion

Proof prerequisites:

- [Safety by inductive invariants](safety-by-inductive-invariants.md)

## Sources

- A. R. Bradley, "SAT-based model checking without unrolling", *VMCAI 2011*, LNCS 6538, Springer, 2011
