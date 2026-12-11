# Substring-free read set

A set `R` of reads is substring-free when no read is a substring
(`<:+:`, `List.IsInfix`) of a different read: a read that occurs in a read of `R` is that read.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Lemma 26 (its hypothesis).
