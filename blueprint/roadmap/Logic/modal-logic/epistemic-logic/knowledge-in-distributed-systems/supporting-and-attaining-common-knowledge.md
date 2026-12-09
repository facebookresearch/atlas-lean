# Supporting and attaining common knowledge

Consider a system with a set $P$ of processors at a given time, and a set of formulas about the real world and the processors' knowledge of it that contains $K_i \varphi$ for every formula $\varphi$ in it and every $i \in P$. Each formula is either true or false at that time, and processor $i$ *knows* a formula $\varphi$ when $K_i \varphi$ is true. Let $p$ be a formula of this set. Processor $i \in P$ *supports* $C p$ if it knows every formula $K_{i_1} K_{i_2} \cdots K_{i_n} p$ with $n \ge 0$ and $i_1, \dots, i_n \in P$, the formula with $n = 0$ being $p$. These are the formulas that constitute $C p = p \land E p \land E^2 p \land \cdots$, where $E^k p$ is the conjunction of the formulas $K_{i_1} \cdots K_{i_k} p$ with $i_1, \dots, i_k \in P$. The system has *attained* $C p$ if every processor in $P$ supports $C p$.

## Remarks

The source defines: "We say that a processor $i$ supports $Cp$, if $i$ knows all the $K_{i_1} K_{i_2} \cdots K_{i_n} p$ formulas that constitute $Cp$ (see introduction). A system has attained $Cp$ if all its members support $Cp$." (p. 54), with $C_G p \equiv p \land E_G p \land E_G^2 p \land \cdots \land E_G^m p \land \cdots$ and $E_G^k p \equiv \bigwedge_{i_j \in G, 1 \le j \le k} K_{i_1} K_{i_2} \cdots K_{i_k} p$ (p. 51). The page counts $p$ itself, the first conjunct of $C_G p$, among these formulas, as the case $n = 0$.

## Depends on

None.

## Sources

- J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed environment", in *Proceedings of the Third Annual ACM Symposium on Principles of Distributed Computing (PODC '84)*, 1984, pp. 50–61, doi:[10.1145/800222.806735](https://doi.org/10.1145/800222.806735), [open copy](https://groups.csail.mit.edu/tds/papers/Halpern/podc84.pdf): p. 51 (the operators $E_G$, $E_G^k$ and $C_G$) and p. 54 (knowledge as deducibility, supporting and attaining $Cp$).
