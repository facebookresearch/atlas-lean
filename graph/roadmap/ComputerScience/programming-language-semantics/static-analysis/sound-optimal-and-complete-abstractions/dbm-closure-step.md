# Dbm Closure Step

For a pivot $k$ and an $n \times n$ matrix $m$ with entries in $R \cup \{+\infty\}$
(`WithTop R`), the pivot update `dbmClosureStep k m` has entry $0$ at $(i, i)$ and
$\min(m_{ij}, m_{ik} + m_{kj})$ at $(i, j)$ for $i \ne j$; addition and minimum are taken in
`WithTop R`, where a summand $+\infty$ makes the sum $+\infty$.
