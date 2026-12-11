# Is DBMNormal Form

Normal-form conditions for an $n \times n$ difference-bound matrix $m$ and a candidate closure
$c$, with entries in $R \cup \{+\infty\}$ for an additive commutative group $R$ with a linear order,
where $D(\cdot)$ is `dbmDomain`:
* $c_{ii} = 0$ for every $i$;
* $m = c$ if and only if $m_{ij} \le m_{ik} + m_{kj}$ for all $i, j, k$ and $m_{ii} = 0$ for all
  $i$;
* whenever $c_{ij} = a$ is finite, some $s \in D(m)$ satisfies $s_j - s_i = a$;
* $D(c) = D(m)$;
* for every matrix $b$ with $D(b) = D(m)$, $c_{ij} \le b_{ij}$ for all $i, j$.
