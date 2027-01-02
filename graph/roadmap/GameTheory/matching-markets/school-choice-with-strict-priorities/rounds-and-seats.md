# Student-proposing deferred acceptance by rounds and by seats

Let the sets of students and colleges be finite, with decidable equality on both. Each side strictly ranks the members of the other side and the outside option. Each college has a nonnegative integer quota.

[Student-proposing deferred acceptance in rounds](../many-to-one-matching/manipulation-by-colleges-in-stable-mechanisms/the-student-optimal-stable-mechanism.md) gives exactly the same assignment as [deferred acceptance on individual seats](../stable-matching-mechanisms-and-incentives/resident-da.md):

- Replace each college by as many numbered seats as its quota. Each seat uses the college's ranking, and students rank the seats first by college, then by increasing seat number, keeping the outside option in its original position relative to the colleges.
- Form the [student-proposing matching](../proposer-optimal-stable-matching/proposal-matching.md) on these seats and [forget the seat numbers](../stable-matching-mechanisms-and-incentives/collapse.md), leaving unmatched students unassigned.

A college of quota zero has no seat in the second procedure and holds no student in the first.
