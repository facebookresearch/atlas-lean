# Strong NP-hardness of copy-number profile transformation

**Strong NP-hardness of copy-number profile transformation** (Cordonnier and Lafond,
Theorem 1). Let $f : \mathbb{N} \times \mathbb{Z} \to \mathbb{N} \cup \{\infty\}$ be a unit-cost
($f(c, \delta) \in \{1, \infty\}$ for all $c, \delta$) and deletion-permissive ($f(c, \delta) = 1$
for all $c$ and all $\delta < 0$) cost function. Then the CNP-transformation problem for $f$
(given copy-number profiles $u, v \in \mathbb{N}^n$ and $k \in \mathbb{N}$, is
$d_f(u, v) \le k$?) is strongly NP-hard, even when $u$ and $v$ have no null positions: there is a
polynomial $p$ with natural-number coefficients such that $B_{f,p}$ is NP-hard
(`Cslib.Complexity.NPHard`: for every decision problem $L$ in NP, some polynomial-time computable
map $g$ on bitstrings satisfies $L(x) = B_{f,p}(g(x))$ for every bitstring $x$), where
$B_{f,p}$ (`boundedTransformationDec`) accepts exactly the encodings of the
triples $(u, v, k)$ with $u$ and $v$ of the same dimension $n$, every copy number of $u$ and $v$
in $[1, p(n)]$, and $d_f(u, v) \le k$. Here $d_f(u, v)$ is the least cost of a sequence of events
$(s, t, \delta)$ transforming $u$ into $v$ ($\infty$ when there is none), an event setting
$u_i \mapsto \max(u_i + \delta, 0)$ on the positions $s \le i \le t$ with $u_i > 0$ and costing
$\max_{s \le i \le t} f(u_i, \delta)$. For $f$ the deletions-only cost function this is hardness
when only deletions are allowed.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, Theorem 1 and section "Background", paragraph "Our results", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
