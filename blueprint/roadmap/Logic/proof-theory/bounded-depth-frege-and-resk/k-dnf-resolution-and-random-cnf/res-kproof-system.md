# Res(k) proof system

The data of `k`-DNF resolution for a CNF `φ` and a width
bound `k`: one-step derivability from earlier lines, valid proof traces, refutations,
and proof size, together with the clauses they satisfy: the axiom and the four rules
(weakening, AND-introduction, AND-elimination, cut) with lines read as finite sets of
terms, so premises match up to order and repetition; every line of a valid trace follows
from its strict prefix and is a `k`-DNF; a refutation is a valid trace whose final line
is the empty DNF `∅`; and the size of a proof is its number of lines.

Terms and `k`-DNFs are `ResK.Term` and `ResK.DNF`: a term is a finite set of literals
read as their conjunction, and a DNF a finite set of terms read as their disjunction,
with the empty DNF `∅` denoting false. A clause is read as the DNF with one singleton
term per literal (`ResK.DNF.ofClause`), and the negation of a term as the DNF with one
negated singleton term per literal (`ResK.Term.negatedDNF`). AND-introduction and cut
range over nonempty terms, following the sources. Res(1) is resolution: a 1-DNF is a
clause, and cut on a singleton term is the resolution rule.
