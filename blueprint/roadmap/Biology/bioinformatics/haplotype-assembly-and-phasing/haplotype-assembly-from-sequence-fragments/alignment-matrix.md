# Alignment matrix of reads

**Alignment matrix of reads** (Ebler, Haukness, Pesout, Marschall and Paten, *Genome Biology*
20 (2019) 116, Methods). An $m \times n$ matrix $M$ of reads (rows) against variant sites
(columns) with $M_{i,j} \in \Sigma_j \cup \{-\}$, the gap $-$ (here `none`) meaning that read $i$
is uninformative at site $j$; no row or column consists of gaps only. Columns are numbered from
$0$.
