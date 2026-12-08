# Chronological backtracking as a Backjump

Suppose a current clause is false, the last
 decision sets `decision`, its variable is not on the earlier prefix, and the current clauses
 entail the clause of negated decisions. Then one can drop that decision and all subsequent
 entries and append its complement as a nondecision, keeping the database unchanged.

## Sources

- Nieuwenhuis, Oliveras, and Tinelli, §2.4, the discussion following Definition 2.4.
