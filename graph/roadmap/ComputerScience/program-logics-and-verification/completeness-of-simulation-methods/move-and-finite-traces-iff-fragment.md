# Moves and finite traces through single-sequence fragments

For an untimed automaton `A`:
* `A.Move s β t` holds exactly when some finite fragment of `A` starts at `s`, ends at `t`, and
  has action labels `labels` with `labels.reduceOption = β`;
* `β` is a finite trace of `A` exactly when some finite fragment of `A` starts in a start state
  and has action labels `labels` with `labels.reduceOption = β`.

## Sources

- N. Lynch and F. Vaandrager, "Forward and backward simulations, Part I: Untimed systems", Information and Computation 121(2):214–233, 1995, Section 2.1 of the author version dated October 31, 1994, https://groups.csail.mit.edu/tds/papers/Lynch/IC95.pdf.
