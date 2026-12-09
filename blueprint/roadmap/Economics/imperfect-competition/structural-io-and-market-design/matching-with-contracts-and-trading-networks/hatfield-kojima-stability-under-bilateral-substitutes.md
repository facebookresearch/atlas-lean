# Hatfield–Kojima stability and strategy-proofness under bilateral and unilateral substitutes

In matching with contracts, bilateral substitutes suffices for the cumulative-offer process to produce a stable allocation, unilateral substitutes yields a doctor-optimal stable allocation, and unilateral substitutes plus law of aggregate demand guarantees doctor strategy-proofness.

Consider a finite matching-with-contracts market $(D, H, X)$ where each doctor $d \in D$ has a strict preference over her contracts $X_d$ and being unmatched, and each hospital $h \in H$ has a strict preference over feasible subsets of $X_h$ inducing choice function $C_h$ (as in [unilateral and bilateral substitutes](unilateral-and-bilateral-substitutes-for-contracts.md)). In the **doctor-proposing cumulative-offer process**, at each step an unmatched doctor proposes her best unproposed acceptable contract to its hospital, and each hospital chooses $C_h(A_h)$ from the cumulative set $A_h$ of all offers it has received so far (so a hospital may choose a contract it previously rejected).

**Theorem (Hatfield–Kojima 2010, Theorems 1, 5, and 7).**

1. **Existence under bilateral substitutes (Theorem 1):** If every hospital's choice function satisfies [bilateral substitutes](unilateral-and-bilateral-substitutes-for-contracts.md), then the cumulative-offer process terminates in at most $|X|$ steps at a **stable** contract allocation (even when substitutes fails and the set of stable allocations need not form a lattice).
2. **Doctor optimality under unilateral substitutes (Theorem 5):** If every hospital's choice function satisfies [unilateral substitutes](unilateral-and-bilateral-substitutes-for-contracts.md), then the cumulative-offer process selects the **doctor-optimal** stable allocation (weakly preferred by every doctor to every other stable allocation).
3. **Strategy-proofness (Theorem 7):** If every hospital's choice function satisfies unilateral substitutes and the law of aggregate demand ($Y \subseteq Y' \implies |C_h(Y)| \le |C_h(Y')|$), then the doctor-proposing cumulative-offer mechanism is **strategy-proof** for doctors.

**Proof sketch.** For Theorem 1, Hatfield and Kojima prove by induction on proposal steps that a hospital never chooses a previously rejected contract $z$ of a doctor $d(z)$ it does not currently hold (after stripping other contracts of $d(x_t)$ and $d(z)$ from the cumulative set and applying bilateral substitutes together with irrelevance of rejected contracts); at termination, any blocking set would contradict this invariant. Under unilateral substitutes, every contract rejected during the process is rejected in every stable allocation (giving Theorem 5), and adding the law of aggregate demand prevents profitable preference manipulation by doctors (Theorem 7).

## Depends on

- [Unilateral and bilateral substitutes for matching with contracts](unilateral-and-bilateral-substitutes-for-contracts.md)

## Proof depends on

- [Unilateral and bilateral substitutes for matching with contracts](unilateral-and-bilateral-substitutes-for-contracts.md)

## Sources

- John William Hatfield and Fuhito Kojima, "Substitutes and stability for matching with contracts", *Journal of Economic Theory* 145(5):1704–1723, 2010, [doi:10.1016/j.jet.2010.01.007](https://doi.org/10.1016/j.jet.2010.01.007), Section 3 (Theorem 1, p. 1710) and Section 4 (Theorem 5, p. 1716; Theorem 7, p. 1719).
