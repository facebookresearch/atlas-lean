# Serial Genealogy

A serially sampled genealogy: $n \ge 2$ sequences sampled at times $s_1 < \dots < s_m$ ($m \ge
1$), with $\mathrm{samples}(j) > 0$ sequences at $s_j$ and `n` in total; coalescent times $c_1 <
\dots < c_{n-1}$, none equal to a sampling time, with $c_1 < s_1$, followed by $c_n = s_m$, the
terminal sampling time ($c_{n-1} < c_n$). The lineage count $l(t)$ is the number of sequences
sampled at times $\ge t$ minus the number of coalescent times $c_k > t$ with $k \le n - 1$; at a
coalescent time it is the count on the descendant side, and $l(c_k) \ge 2$ for $k \le n - 1$. For $2
\le k \le n$, the interval $[c_{k-1}, c_k]$ is cut at exactly the sampling times strictly inside it
into $\mathrm{segments}(k)$ pieces, on whose interiors `l` equals $\mathrm{segment\_lineages}(k,
i)$. Sampling endpoints do not affect the interval integrals.
