# Six-addition RUP/DRAT/LRAT refutation of PHP^3_2 with hole-2 deletion

The $6$-variable, $9$-clause formula $\mathrm{PHP}^3_2$ admits an explicit six-addition RUP/LRAT refutation (with a DRAT deletion eliminating all six clauses mentioning hole $2$ after addition $3$), where every addition is verified by unit propagation with at most $3$ clause hints.

Let $F_0 = \{C_1, \dots, C_9\}$ be the concrete pigeonhole CNF formula $\mathrm{PHP}^3_2$ over variables $x_{i,j}$ ($i \in \{1,2,3\}$, $j \in \{1,2\}$).

**Theorem (Worked RUP/DRAT/LRAT certificate for $\mathrm{PHP}^3_2$).** The following six-addition DRAT/LRAT sequence (with a DRAT deletion step between additions $3$ and $4$ eliminating all six clauses mentioning hole $2$) is a valid, hint-verified refutation of $F_0$:

1. *Addition 1:* Add $C_{10} = (x_{1,1} \vee x_{2,1})$ with LRAT hints $[1, 2, 7]$: assuming $\neg x_{1,1}, \neg x_{2,1}$, unit propagation yields $x_{1,2}$ from $C_1$, $x_{2,2}$ from $C_2$, and conflict on $C_7 = (\neg x_{1,2} \vee \neg x_{2,2})$.
2. *Addition 2:* Add $C_{11} = (x_{1,1} \vee x_{3,1})$ with LRAT hints $[1, 3, 8]$: assuming $\neg x_{1,1}, \neg x_{3,1}$, unit propagation yields $x_{1,2}$ from $C_1$, $x_{3,2}$ from $C_3$, and conflict on $C_8 = (\neg x_{1,2} \vee \neg x_{3,2})$.
3. *Addition 3:* Add $C_{12} = (x_{2,1} \vee x_{3,1})$ with LRAT hints $[2, 3, 9]$: assuming $\neg x_{2,1}, \neg x_{3,1}$, unit propagation yields $x_{2,2}$ from $C_2$, $x_{3,2}$ from $C_3$, and conflict on $C_9 = (\neg x_{2,2} \vee \neg x_{3,2})$.
   - *DRAT deletion:* Delete $C_1, C_2, C_3, C_7, C_8, C_9$ (all six clauses mentioning hole-$2$ variables $x_{1,2}, x_{2,2}, x_{3,2}$, consisting of the three pigeon clauses and the three hole-$2$ exclusivity clauses), leaving the active clause set $\{C_4, C_5, C_6, C_{10}, C_{11}, C_{12}\}$ over $x_{1,1}, x_{2,1}, x_{3,1}$ (preserving satisfiability by subset monotonicity).
4. *Addition 4:* Add $C_{13} = (x_{1,1})$ with LRAT hints $[10, 11, 6]$: assuming $\neg x_{1,1}$, unit propagation yields $x_{2,1}$ from $C_{10}$, $x_{3,1}$ from $C_{11}$, and conflict on $C_6 = (\neg x_{2,1} \vee \neg x_{3,1})$.
5. *Addition 5:* Add $C_{14} = (\neg x_{1,1})$ with LRAT hints $[4, 5, 12]$: assuming $x_{1,1}$, unit propagation yields $\neg x_{2,1}$ from $C_4$, $\neg x_{3,1}$ from $C_5$, and conflict on $C_{12} = (x_{2,1} \vee x_{3,1})$.
6. *Addition 6:* Add $C_{15} = \bot$ (the empty clause) with LRAT hints $[13, 14]$: unit propagation on $C_{13} = (x_{1,1})$ falsifies $C_{14} = (\neg x_{1,1})$, reaching conflict.

Expanding additions $1$ through $5$ into $2$ binary resolution steps each ($C_{10} = \mathrm{Res}(\mathrm{Res}(C_1, C_7), C_2)$, etc.) and addition $6$ into $1$ binary resolution step ($\bot = \mathrm{Res}(C_{13}, C_{14})$) yields an explicit $11$-step binary resolution refutation; by DRAT/LRAT step soundness, $\mathrm{PHP}^3_2$ is unsatisfiable.

**Proof.** Each of the six addition steps satisfies the exact LRAT positive-hint unit-propagation condition checked directly against the active clause database above: additions $1$–$3$ reference only clauses in $F_0$; after the DRAT deletion, additions $4$ and $5$ reference only the six retained clauses $\{C_4, C_5, C_6, C_{10}, C_{11}, C_{12}\}$ (via hints $[10, 11, 6]$ and $[4, 5, 12]$), and addition $6$ references the two newly added unit clauses $C_{13}$ and $C_{14}$ (via hints $[13, 14]$), referencing no deleted clause. Applying the DRAT addition-and-deletion step soundness theorem (and hint-guided LRAT verification soundness) certifies that $F_0$ is unsatisfiable.

## Depends on

- [The pigeonhole CNF formula PHP^3_2](pigeonhole-cnf-php-3-2-definition.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)
- [Linear-time soundness of hint-guided LRAT verification](lrat-linear-time-verification-soundness.md)

## Proof depends on

- [The pigeonhole CNF formula PHP^3_2](pigeonhole-cnf-php-3-2-definition.md)
- [Soundness of Reverse Unit Propagation (RUP) clause addition](rup-soundness-via-unit-propagation.md)
- [Step soundness of DRAT addition and deletion certificates](drat-deletion-and-step-soundness.md)
- [Linear-time soundness of hint-guided LRAT verification](lrat-linear-time-verification-soundness.md)

## Sources

- A. Haken, "The intractability of resolution", *Theoretical Computer Science* 39:297–308, 1985, [doi:10.1016/0304-3975(85)90144-6](https://doi.org/10.1016/0304-3975(85)90144-6) (Section 2: $\mathrm{PHP}^{n+1}_n$ clause encoding).
- N. Wetzler, M. J. H. Heule, and W. A. Hunt Jr., "DRAT-trim: efficient checking and trimming using expressive clausal proofs", in *SAT 2014*, LNCS 8561, Springer, 2014, pp. 422–429, [doi:10.1007/978-3-319-09284-3_31](https://doi.org/10.1007/978-3-319-09284-3_31) (Sections 2–3: RUP and deletion certificate verification).
- L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt Jr., M. Kaufmann, and P. Schneider-Kamp, "Efficient certified RAT verification", in *CADE-26*, LNCS 10395, Springer, 2017, pp. 220–236, [doi:10.1007/978-3-319-63046-5_14](https://doi.org/10.1007/978-3-319-63046-5_14) (Sections 3–4: LRAT hint-guided RUP checking).
