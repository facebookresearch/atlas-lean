# Active rows of a column

**Active rows of a column** (Ebler et al., *Genome Biology* 20 (2019) 116, Methods). Row $i$
is active at column $j$ if its first non-gap entry is at or before $j$ and its last non-gap entry
is at or after $j$: $A_j$ is the set of rows with a non-gap entry at a column $j' \le j$ and one
at a column $j'' \ge j$. Columns are numbered from $0$, and $A_j = \emptyset$ for $j \ge n$.
