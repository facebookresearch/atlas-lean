# School-choice lotteries

A finite school-choice market has strict student preferences accepting every school, weak school priorities, and positive integer quotas totaling the number of students. A random matching is a nonnegative matrix with unit student row sums and school column sums equal to quotas. Ex ante stability excludes a higher-priority student's chance of receiving a worse school while a lower-priority student has positive probability at the preferred school; strong ex ante stability also excludes discrimination among equal-priority students.

## Idea

Fairness can be assessed on assignment probabilities before a lottery is drawn, not only on each realized matching. A blocking pair in a positive-probability realization produces ex ante justified envy, which explains the support result below.

## Statements

- [Ex ante stability](is-ex-ante-stable.md): the condition tests which entries are positive, so it makes sense for any real matrix, not just a random matching.
- [School-choice problem](problem.md)
- [Random matching](is-random-matching.md)
- [Matching](is-matching.md)
- [Lottery over matchings](is-lottery.md)
- [Matrix induced by weights on assignments](induced.md)
- [Stable matching](is-stable.md)
- [Ex post stability](is-ex-post-stable.md)
- [Strong ex ante stability](is-strongly-ex-ante-stable.md)
- [Lotteries inducing an ex ante stable random matching are over stable matchings](lotteries-inducing-an-ex-ante-stable-random-matching-are-over-stable-matchings.md)

## Related topics

- [The school-choice model and stability](../../school-choice-with-strict-priorities/school-choice-model.md): deterministic assignments with strict priorities.
- [Random Assignment](../../../social-choice/random-assignment/README.md): assignment without school priorities.

## Sources

- Onur Kesten and M. Utku Ünver, ["A theory of school-choice lotteries"][kestenUnver2015lotteries], Theoretical Economics 10 (2015), 543–595, Sections 3, 4.1 and 4.2.

[kestenUnver2015lotteries]: https://www.econometricsociety.org/publications/theoretical-economics/2015/05/27/A-theory-of-school-choice-lotteries/file/1558-13036-1-PB.pdf
