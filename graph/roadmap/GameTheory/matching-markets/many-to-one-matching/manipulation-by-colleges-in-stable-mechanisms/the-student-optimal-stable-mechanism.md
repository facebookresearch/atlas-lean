# The student-optimal stable mechanism

Take finite sets of students and colleges, with decidable equality on both. The reported profile $(P, q)$ gives each student $s$ a strict total order $P_s$ on colleges and being unassigned, and each college $c$ a strict total order $P_c$ on students and an empty seat, together with a nonnegative integer quota $q_c$. A partner is acceptable if ranked above the outside option.

In *student-proposing deferred acceptance*, start with no applications and no students held. In each round:

- Each student who is not held applies to their most preferred acceptable college among those they have not yet applied to, if any.
- Each college considers its previously held students and its new applicants together. It holds the highest-ranked acceptable students up to its quota and rejects the rest. A college of quota zero rejects everyone.

Stop when no student applies. The *student-optimal stable mechanism* (SOSM) maps $(P, q)$ to the matching $\varphi(P, q)$ that assigns each student to the college holding them, or leaves them unassigned if none does. A student applies to a college during the procedure if they do so in some round.

## Related topics

- [The rejection-chains algorithm](the-rejection-chains-algorithm.md) continues from the matching and applications made during deferred acceptance.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section I.A and Appendix B.1.2 (the student-optimal stable mechanism and the applications made while running it); read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
