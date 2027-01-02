# Axioms for deferred acceptance

On the domain of all subpopulations of a fixed student set, an individually rational student-assignment rule is student-proposing deferred acceptance for some profile of acceptant and substitutable school priorities if and only if it is non-wasteful, weakly Maskin monotonic and population monotonic.

**Setting.** There are finite sets of students $I$ and schools $S$ with capacities $q_s\geq1$; each student has a strict preference $P_i$ over $S\cup\{\emptyset\}$. A rule $\varphi$ maps every preference profile to a matching respecting capacities. A school priority is a choice function $\mathrm{Ch}_s$ on sets of students; it is substitutable if $i\in\mathrm{Ch}_s(J)$ and $i\in J'\subseteq J$ imply $i\in\mathrm{Ch}_s(J')$, and acceptant if $|\mathrm{Ch}_s(J)|=\min\{|J|,q_s\}$. The rule $\varphi$ is non-wasteful if $s\,P_i\,\varphi_i(P)$ implies that $s$ is filled to capacity at $\varphi(P)$. A profile $P'$ is a monotonic transformation of $P$ at a matching $\mu$ if, for each student, every school she ranks above $\mu(i)$ under $P'_i$ is also ranked above $\mu(i)$ under $P_i$. The rule is weakly Maskin monotonic if, whenever $P'$ is a monotonic transformation of $P$ at $\varphi(P)$, every student weakly prefers $\varphi(P')$ to $\varphi(P)$ under $P'$.

**Theorem (Kojima and Manea 2010).** On the domain of all subpopulations of a fixed student set, an individually rational rule is student-proposing deferred acceptance for some profile of acceptant, substitutable priorities if and only if it satisfies non-wastefulness, weak Maskin monotonicity and population monotonicity. Population monotonicity means that removing students, with school capacities and remaining students' preferences fixed, weakly improves each remaining student's assignment.

## Expansion

- Check that deferred acceptance with acceptant substitutable priorities is individually rational, non-wasteful, weakly Maskin monotonic and population monotonic.
- Conversely, for a rule with all these properties, define each school's choice from a set of students using the rule's outcomes for that subpopulation at profiles where all its students rank the school first.
- Show these choice functions are acceptant and substitutable, and that the rule's outcome is stable and student-optimal with respect to them, hence equals deferred acceptance.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Kojima and M. Manea, Axioms for Deferred Acceptance, Econometrica 78(2) (2010) 633-653: [doi:10.3982/ecta7443](https://doi.org/10.3982/ecta7443).
