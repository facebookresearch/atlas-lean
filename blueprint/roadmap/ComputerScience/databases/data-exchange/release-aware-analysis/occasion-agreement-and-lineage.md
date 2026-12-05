# Agreement and source pointers at an occasion key

An occasion represents one observation even when several source rows describe it. A canonical entry exists only when every represented row decodes and rows assigned to the same occasion agree on both the study unit and the optional value.

Fix a release decoder $D$ and a finite list $S$ satisfying [consistency of decoded source pointers](consistent-decoded-pointers.md). Write $P$ for the set of pointers in the list; repeated visits to the same pointer do not introduce a new source row.

Put $F_o=\{s\in P:\exists u,v,\ D(s)=(o,u,v)\}$. Define its **canonical map** $C_S$ to be absent at $o$ if $F_o$ is empty; otherwise its entry is $(u,v,F_o)$, where $(u,v)$ is the unique payload witnessed by a member of $F_o$. The domain is finite and each stored source set is nonempty. A list with a decoding failure or with disagreeing payloads has no canonical success result under this convention.

## Why this is well-defined

Nonemptiness supplies a witness; the functional dependency from occasion to payload makes the witness immaterial. Distinct pointers carrying the same payload belong to the same source set, not to two output entries. Distinct occasion keys with equal payloads remain two entries. With pointers `(alpha,c)` and `(beta,c)` the source set has both members, even if the normalized value is the same. Dropping one pointer can leave the total unchanged while falsifying this specification.

## Depends on

- [Consistency of decoded source pointers](consistent-decoded-pointers.md)

## Proof depends on

- [Consistency of decoded source pointers](consistent-decoded-pointers.md)

## Sources

- [Abiteboul, Hull and Vianu, *Foundations of Databases*, §8.2, Definition 8.2.1](https://webdam.di.ens.fr/Alice/pdfs/Chapter-8.pdf): satisfaction of a functional dependency is pairwise agreement. Apply it to the decoded relation and the dependency from occasion to unit and cell.
- [W3C, *XQuery 3.1*, §3.12.7, Group By Clause (2017)](https://www.w3.org/TR/2017/REC-xquery-31-20170321/#id-group-by): grouping retains members of each key class. Here pointer membership is set-valued, so repeated visits to one pointer count only once. [PROV-DM §§5.1–5.2 (2013)](https://www.w3.org/TR/2013/REC-prov-dm-20130430/) supplies the usage and derivation vocabulary, not an eligibility decision.
