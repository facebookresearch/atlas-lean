# When top trading cycles equals deferred acceptance

For a priority structure with capacities, the top trading cycles mechanism coincides with student-optimal deferred acceptance for all preference profiles exactly when the priorities are Kesten-acyclic, which is also exactly when top trading cycles is fair, resource monotonic or population monotonic.

**Setting.** Fix finite sets of students and schools, capacities $q_s\geq1$ and strict priorities $\succ_s$. For each preference profile, $\mathrm{DA}$ denotes student-proposing deferred acceptance and $\mathrm{TTC}$ the top trading cycles mechanism, in which schools point to their highest-priority remaining student and students to their favorite school with remaining seats, while a student with no acceptable school left leaves unmatched. A mechanism is fair if its outcome never has justified envy; resource monotonic if lowering the initial supply of one school (holding the others fixed) gives two allocations weakly Pareto ordered in one direction or the other; and population monotonic if restricting to any subset of the initial students, with restricted priorities, gives two allocations weakly Pareto ordered in one direction or the other for those students.

**Theorem (Kesten 2006).** The following are equivalent:

- $\mathrm{TTC}(P)=\mathrm{DA}(P)$ for every preference profile $P$;
- $\mathrm{TTC}$ is fair;
- $\mathrm{TTC}$ is resource monotonic;
- $\mathrm{TTC}$ is population monotonic;
- the priority structure is [Kesten-acyclic](kesten-acyclic-priorities.md).

Moreover, whenever $\mathrm{DA}$ fails to be Pareto efficient at a problem, $\mathrm{TTC}$ fails to be fair at that problem.

## Expansion

- Show that a Kesten cycle yields preferences at which $\mathrm{TTC}$ produces justified envy and differs from $\mathrm{DA}$, and that the same configuration violates resource and population monotonicity.
- Under Kesten-acyclicity, show that $\mathrm{DA}$ is Pareto efficient and that $\mathrm{TTC}$ trading cycles never let a student overtake a higher-priority student, so $\mathrm{TTC}$ is fair.
- Conclude equality: a fair and efficient outcome under acyclic priorities must be the student-optimal stable matching.

## Depends on

- [Kesten acyclicity](kesten-acyclic-priorities.md)

## Proof depends on

- [Kesten acyclicity](kesten-acyclic-priorities.md)

## Sources

- O. Kesten, On two competing mechanisms for priority-based allocation problems, Journal of Economic Theory 127(1) (2006) 155-171: [publisher record](https://www.sciencedirect.com/science/article/pii/S0022053104002194).
