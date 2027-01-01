# Boston (immediate acceptance) mechanism

The Boston mechanism assigns students to schools in rounds: in round $k$ every still-unassigned student applies to the $k$-th school on her list, and each school permanently admits applicants by priority up to its remaining capacity.

**Setting.** A school choice problem consists of a finite set $I$ of students, a finite set $S$ of schools with capacities $q_s\geq1$, and a strict priority order $\succ_s$ on $I$ for each school $s$. Each student reports a strict ranking of a subset of $S$; schools she does not list are unacceptable to her.

**Definition (Boston mechanism).**

- Round 1: each student who lists at least one school applies to her first-listed school. Each school $s$ admits its applicants in order of $\succ_s$ until its $q_s$ seats are filled or applicants run out, and rejects the rest. Admissions are final.
- Round $k\geq2$: each unassigned student who lists at least $k$ schools applies to her $k$-th listed school. Each school $s$ with $q_s^k$ seats still unfilled admits its round-$k$ applicants in order of $\succ_s$ up to $q_s^k$, and rejects the rest.
- The procedure stops when no unassigned student has a school left to apply to; it ends after at most $|S|$ rounds. Unassigned students remain unmatched.

**Remarks.**

- Unlike deferred acceptance, acceptance is immediate and permanent, so a student's priority at a school matters only relative to students who apply there in the same round while seats remain.
- Truthful reporting is not a dominant strategy: ranking a popular school first can cost a student a seat at her second choice.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Abdulkadiroglu and T. Sonmez, School Choice: A Mechanism Design Approach, American Economic Review 93(3) (2003) 729-747: [doi:10.1257/000282803322157061](https://doi.org/10.1257/000282803322157061).
- Related record: A. Abdulkadiroglu, P. A. Pathak, A. E. Roth and T. Sonmez, Changing the Boston School Choice Mechanism, NBER Working Paper 11965 (2006): [doi:10.3386/w11965](https://doi.org/10.3386/w11965).
