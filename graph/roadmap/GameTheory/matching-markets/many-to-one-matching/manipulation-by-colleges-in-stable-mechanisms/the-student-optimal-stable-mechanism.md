# The student-optimal stable mechanism

In a [college-admissions market](college-admissions-with-responsive-preferences-and-dropping-strategies.md) with reported lists and quotas $(P, q)$, *student-proposing deferred acceptance* runs in rounds:

- in each round, every student who is not held by a college and has an acceptable college she has not yet applied to applies to her $P_s$-best such college;
- each college $c$ considers the students it holds together with its new applicants, holds the $P_c$-best acceptable ones up to its quota $q_c$, and rejects the others;
- the procedure stops when no student applies, and each student is matched to the college holding her.

The *student-optimal stable mechanism* (SOSM) maps every reported profile $(P, q)$ to the matching $\varphi(P, q)$ that this procedure produces. A student *applies to* a college while running the SOSM if she does so in some round.

The source works with the SOSM through this procedure, including the colleges each student has applied to, which the rejection-chains algorithm continues from.

## Depends on

- [College admissions with responsive preferences and dropping strategies](college-admissions-with-responsive-preferences-and-dropping-strategies.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Fuhito Kojima and Parag A. Pathak, "Incentives and stability in large two-sided matching markets", American Economic Review 99 (2009), 608–627, Section I.A and Appendix B.1.2 (the student-optimal stable mechanism and the applications made while running it); read in the published article as posted by MIT Economics and its online appendix on the American Economic Association site. <https://doi.org/10.1257/aer.99.3.608>
