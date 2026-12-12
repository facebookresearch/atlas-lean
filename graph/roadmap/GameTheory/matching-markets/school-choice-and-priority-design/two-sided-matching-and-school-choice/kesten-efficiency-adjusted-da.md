# Efficiency-adjusted deferred acceptance

Kesten's efficiency-adjusted deferred acceptance mechanism lets students waive priorities that only block others; with full consent its outcome is Pareto efficient and weakly Pareto dominates deferred acceptance, while consenting never changes a student's own assignment.

**Setting.** A school choice problem has finite sets of students and schools, capacities $q_s\geq1$, strict priorities and strict student preferences. In a run of student-proposing deferred acceptance, a student $i$ is an interrupter for school $s$ if $i$ is tentatively held by $s$ at some step $t$, is rejected by $s$ at a later step $t'$, and at least one other student is rejected by $s$ at a step in $\{t,\dots,t'-1\}$. Each student either consents or not to waive her priority at schools for which she is an interrupter. The efficiency-adjusted deferred acceptance mechanism (EADAM) runs deferred acceptance, finds the last step at which a consenting interrupter is rejected, removes from the preference list of each consenting interrupter rejected at that step the school she interrupts, reruns deferred acceptance, and repeats until no consenting interrupter remains.

**Theorem (Kesten 2010).**

- If all students consent, the EADAM outcome is Pareto efficient and every student weakly prefers it to the deferred acceptance outcome.
- For any consent profile, every student weakly prefers the EADAM outcome to the deferred acceptance outcome, and a student's own assignment is the same whether or not she consents.
- EADAM is not strategy-proof; more generally, on the class of all school choice problems no Pareto efficient and strategy-proof mechanism weakly Pareto dominates deferred acceptance at every profile.

## Expansion

- Show that removing an interrupted school from a consenting interrupter's list does not change that student's final assignment, using that hers is the last interruption; that she is rejected there does not suffice by itself.
- Show that each rerun weakly improves every student, since the removed applications only caused rejection chains.
- With full consent, show that the process ends at a matching with no Pareto-improving cycle, using that every inefficiency of deferred acceptance stems from interrupters.
- For the impossibility, take a three-student example in which any efficient improvement over deferred acceptance creates a profitable misreport.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Kesten, School Choice with Consent, Quarterly Journal of Economics 125(3) (2010) 1297-1348: [doi:10.1162/qjec.2010.125.3.1297](https://doi.org/10.1162/qjec.2010.125.3.1297).
