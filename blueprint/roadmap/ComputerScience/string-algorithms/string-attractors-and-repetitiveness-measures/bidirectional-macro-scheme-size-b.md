# Bidirectional macro scheme size $b$

This page fixes the repetitiveness measure of a string that comes from parsings whose copied phrases may take their sources from either side. The question is how few phrases such a self-referential parsing of the string needs while still decoding every position.

**Definition.** Let $T$ be a string over a finite alphabet. A *bidirectional macro scheme* (Storer–Szymanski) factorizes $T$ into phrases, each a single letter or a copy of another occurrence in $T$ (to the left or to the right), such that following the copy pointers from every position terminates at a letter phrase; here each position of a copy phrase points to the corresponding position of the occurrence it copies. $b(T)$ denotes the minimum number of phrases.

## Sources

- James A. Storer, Thomas G. Szymanski, "Data Compression via Textual Substitution", Journal of the ACM 29(4) (1982) — definition of bidirectional macro schemes.
- Gonzalo Navarro, "Indexing Highly Repetitive String Collections, Part I: Repetitiveness Measures", ACM Computing Surveys 54(2) (2021), arXiv:2004.02781 — Section 3, bidirectional macro schemes (definition of the measure $b$).
