# Compositional under-approximate non-termination logic

A *compositional under-approximate non-termination logic* proves program divergence modularly using divergence triples $[P]\, C\, [\infty]$—asserting that every state satisfying $P$ admits an infinite execution of $C$—coupled with under-approximate terminating summaries $[P]\, C\, [\mathrm{ok} : Q]$ and local heap framing.

Define a divergence judgment $[P]\, C\, [\infty]$ to be *valid* if every store-heap state $\sigma \models P$ admits an infinite operational execution trace of $C$ starting from $\sigma$:

$$\forall \sigma,\; \sigma \models P \implies (C, \sigma) \Uparrow.$$

Core compositional proof rules link finite reachability to divergence:

- **Divergence loop rule (quasi-invariant / recurrent precondition)**: if $[P]\, C\, [\mathrm{ok} : Q]$ (under-approximate body summary) with $P \subseteq B$ and every state in $P$ reaches some state back in $P$ (for instance $P \models Q$ under deterministic or total-body execution, or existence of a recurrent subset $P$), then $[P]\, (\mathbf{while}\, B\, \mathbf{do}\, C)\, [\infty]$;
- **Sequential composition**: if $[P]\, C_1\, [\infty]$, then $[P]\, (C_1; C_2)\, [\infty]$; if $[P]\, C_1\, [\mathrm{ok} : Q]$ with $Q$ non-empty and $[Q]\, C_2\, [\infty]$, then any pre-state reaching $Q$ diverges in $C_1; C_2$;
- **Consequence & framing**: strengthening $P$ preserves validity ($P' \models P \implies [P']\, C\, [\infty]$), and over heap commands satisfying locality, framing $[P]\, C\, [\infty]$ with a disjoint frame $R$ yields $[P \ast R]\, C\, [\infty]$.

## Depends on

- [Recurrent sets for non-termination](recurrent-sets-for-nontermination.md)
- [Soundness of incorrectness logic](../../incorrectness-logic/soundness-of-incorrectness-logic.md)

## Proof depends on

None.

## Sources

- A. Gupta, T. A. Henzinger, R. Majumdar, A. Rybalchenko and R.-G. Xu, "Proving Non-Termination", *Proceedings of POPL 2008*, ACM, 2008, pp. 147–158, [DOI 10.1145/1328438.1328459](https://doi.org/10.1145/1328438.1328459), Sections 2–3.
- N. Zilberstein, D. Dreyer and A. Silva, "Outcome Logic: A Unifying Foundation for Correctness and Incorrectness Reasoning", *Proceedings of the ACM on Programming Languages* 7(OOPSLA1), 2023, Article 93, [DOI 10.1145/3586045](https://doi.org/10.1145/3586045), Sections 2 and 5.
- E. de Vries and V. Koutavas, "Reverse Hoare Logic", *Proceedings of SEFM 2011*, LNCS 7041, Springer, 2011, pp. 155–171, [DOI 10.1007/978-3-642-24690-6_12](https://doi.org/10.1007/978-3-642-24690-6_12), Section 2.
