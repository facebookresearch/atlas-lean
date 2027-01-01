# The school-choice model and stability

Let $S$ be a finite set of students and $C$ a set of schools. Each student $s$ has a strict total order $\succ_s$ on $C \cup \{\varnothing\}$, where $\varnothing$ means staying unassigned. A school $c$ is acceptable to $s$ if $c \succ_s \varnothing$. Each school $c$ has a nonnegative integer capacity $q_c$ and a strict total priority order $\succ_c$ on all students. It ranks [an empty seat last](../rural-hospitals-theorem/single-ranked-last.md).

A [many-to-one assignment](../stable-matching-mechanisms-and-incentives/assignment.md) $\mu$ gives each student $s$ one outcome $\mu(s) \in C \cup \{\varnothing\}$. The roster $\mu(c) = \{s \in S : \mu(s) = c\}$ has at most $q_c$ members. Individual rationality means that every assigned student finds their school acceptable.

The assignment is *stable* if it is individually rational and no student and school [block it](../stable-matching-mechanisms-and-incentives/blocks.md): no student prefers a school to their outcome when that school would admit them into a vacancy or in place of a lower-priority student. Empty rosters and unassigned students are allowed.
