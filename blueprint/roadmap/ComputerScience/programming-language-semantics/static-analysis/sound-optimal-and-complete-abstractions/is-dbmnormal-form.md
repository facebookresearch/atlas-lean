# Is DBMNormal Form

Normal-form conditions for a DBM `m` and its proposed closure `c`:
* `c i i = 0` for every `i`;
* `m = c ↔ (∀ i j k, m i j ≤ m i k + m k j) ∧ ∀ i, m i i = 0`, with both
  the triangle inequalities and the zero diagonal imposed on `m`;
* whenever `c i j = ↑a` is finite, some `s ∈ dbmDomain m` satisfies `s j - s i = a`;
* `dbmDomain c = dbmDomain m`;
* for every matrix `b` with `dbmDomain b = dbmDomain m`, `c i j ≤ b i j` for all `i, j`.
