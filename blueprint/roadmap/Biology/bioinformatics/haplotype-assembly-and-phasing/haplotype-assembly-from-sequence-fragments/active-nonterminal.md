# Active non-terminal rows of a column

**Active non-terminal rows of a column** (Ebler et al., *Genome Biology* 20 (2019) 116,
Methods). Row $i$ is terminal at column $j$ if its last non-gap entry is at $j$, or $j$ is the
last column; $A'_j$ is the set of rows active at $j$ that are not terminal there, which are the
rows with a non-gap entry at a column $j' \le j$ and one at a column $j'' > j$. Columns are
numbered from $0$.
