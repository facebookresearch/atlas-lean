# Stable improvement cycle

With weak school priorities, a stable improvement cycle is a cycle of students, each desiring the next student's school and having top priority there among all students who desire it; trading seats along the cycle keeps the matching stable and makes every student in it better off.

**Setting.** There are finite sets $I$ of students and $S$ of schools, capacities $q_s\geq1$, weak priority orders $\succsim_s$ on $I$ (complete and transitive, ties allowed, strict part $\succ_s$), and strict student preferences $P_i$ over $S\cup\{\emptyset\}$, where $\emptyset$ is being unassigned. A matching $\mu$ is stable if it is individually rational, non-wasteful (if $s\,P_i\,\mu(i)$ then $s$ is full) and has no justified envy (if $s\,P_i\,\mu(i)$ then no $j$ with $\mu(j)=s$ satisfies $i\succ_s j$).

**Definition (stable improvement cycle).** Let $\mu$ be stable and, for each school $s$, let $D_s=\{i\in I:s\,P_i\,\mu(i)\}$ be the students who desire $s$. A stable improvement cycle of $\mu$ is a list of distinct students $i_1,\dots,i_n$ with $n\geq2$, each assigned to a school $s_l=\mu(i_l)\in S$, such that for every $l$ (indices modulo $n$):

- $s_{l+1}\,P_{i_l}\,s_l$, and
- $i_l$ is a $\succsim_{s_{l+1}}$-maximal element of $D_{s_{l+1}}$.

Executing the cycle produces $\mu'$ with $\mu'(i_l)=s_{l+1}$ for all $l$ and $\mu'(j)=\mu(j)$ for all other students.

**Remarks.**

- The matching $\mu'$ is again stable, every student in the cycle strictly prefers $\mu'$, and no other student's assignment changes.
- With strict priorities the student-optimal stable matching admits no stable improvement cycle, since executing one would yield a stable matching that every student weakly prefers and some strictly prefer.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Erdil and H. Ergin, What's the Matter with Tie-Breaking? Improving Efficiency in School Choice, American Economic Review 98(3) (2008) 669-689: [doi:10.1257/aer.98.3.669](https://doi.org/10.1257/aer.98.3.669).
