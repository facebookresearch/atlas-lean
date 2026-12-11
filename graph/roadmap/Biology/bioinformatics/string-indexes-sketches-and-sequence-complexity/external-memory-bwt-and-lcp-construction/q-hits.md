# Offsets of the $q$-hits of an alignment

For a natural number $q$ and an alignment
$A = A_0 \cdots A_{n-1}$, this is the set of offsets $i \in \{0, \dots, n - q\}$ such that the
columns $A_i, \dots, A_{i+q-1}$ are all match columns, read through the $q$-grams `qGram` of
the column word $A$. It is empty when $q > n$.

## Sources

- B. Kehr, D. Weese, K. Reinert, "STELLAR: fast and exact local alignments", BMC Bioinformatics 12 (Suppl. 9) (2011) S15, Methods, section "Filtering phase", first paragraph, https://doi.org/10.1186/1471-2105-12-S9-S15
