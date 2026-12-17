# Transitive arcs are the reducible arcs

For a substring-free read set, an arc is transitive
(another arc entering the same read has a left extension that is a suffix of its own) exactly
when it is reducible (another path of the overlap graph between the same reads has the same
assembly) and exactly when it is a transitive suffix–prefix match; so the irreducible arcs are the
arcs of the string graph `IsStringArc`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (the characterization of string graphs by left extensions, after Myers).
