# Breaking points are bounded by a level of at most 2n − 1 lines

Let $(p, H)$ be an apportionment instance with $n \ge 1$ states. At most $2n - 1$ of its seat lines meet the threshold $\lambda_H$. Let $F$ be the family of the seat lines that meet $\lambda_H$, and let $k$ be the number of seat lines that lie strictly below $\lambda_H$ on all of $[0, 1]$. Then $1 \le H - k \le |F|$ and $\lambda_H = \lambda^F_{H - k}$ on $[0, 1]$. Consequently the number of breaking points of $(p, H)$ in $(0, 1)$ is at most the number of vertices of $\lambda^F_{H - k}$ in $(0, 1)$.

## Remarks

For a family of lines in general position, the graph of $\lambda^F_h$ is the $(h - 1)$-level of the arrangement, and its vertices are the vertices of that level, so the last clause bounds the breaking points by the complexity of a level in an arrangement of at most $2n - 1$ lines. This is the upper half of the source's Theorem 1. Its numerical consequence (Corollary 1, through known bounds on the complexity of levels) and its lower half, which builds apportionment instances from arrangements of lines in general position with rational slopes, are not stated here.

## Proof sketch

Write $\ell_{i,t}$ for the seat lines and $\lambda = \lambda_H$. Lines are counted as indexed members $(i, t)$ of $L(p, H)$; two members with $p_i = p_j$ may coincide as functions, and a bound on indexed members bounds distinct functions too.

1. *Basic facts.* Each $\ell_{i,t}$ is strictly increasing, with slope $1/p_i$. Within a state, $\ell_{i,t}(\delta) < \ell_{i,t+1}(\delta)$ for every $\delta$, and $\ell_{i,t}(1) = (t + 1)/p_i = \ell_{i,t+1}(0)$. As the $H$-th smallest of finitely many strictly increasing continuous functions, $\lambda$ is continuous and strictly increasing, and $\lambda(0) \ge 0$. At each $\delta$ fewer than $H$ seat values are $< \lambda(\delta)$ and at least $H$ are $\le \lambda(\delta)$. For each state $i$ the $t$ with $\ell_{i,t}(\delta) \le \lambda(\delta)$ form an initial segment $\{0, \dots, c_i(\delta) - 1\}$, so a line $\ell_{i,t}$ with $\ell_{i,t}(\delta) = \lambda(\delta)$ has $t = c_i(\delta) - 1$.
2. *Lines below a higher line stay below.* If $\ell_{i,t}(\delta') \le \lambda(\delta')$ and $t' < t$, then $\ell_{i,t'}(\delta'') < \lambda(\delta'')$ for every $\delta'' \ge \delta'$. For $\delta'' = \delta'$ this holds because $\ell_{i,t'}(\delta') < \ell_{i,t}(\delta')$. For $\delta'' > \delta'$ it holds because $\ell_{i,t'}(\delta'') \le \ell_{i,t'}(1) \le \ell_{i,t}(0) \le \ell_{i,t}(\delta') \le \lambda(\delta') < \lambda(\delta'')$.
3. *The set $\hat L(\delta)$.* Let $\hat L(\delta)$ be the set of members $(i, t')$ such that $\ell_{i,t}(\delta') \le \lambda(\delta')$ for some $t > t'$ and some $\delta' \le \delta$. It grows with $\delta$, and by step 2 its members are strictly below $\lambda$ on $[\delta, 1]$, so none of them meets $\lambda$ at a point of $[\delta, 1]$. Taking $\delta' = 0$ shows $|\hat L(0)| = \sum_i \max(c_i(0) - 1, 0) \ge \sum_i c_i(0) - n \ge H - n$. By step 2 every member of $\hat L(1)$ is strictly below $\lambda$ at $1$, so $|\hat L(1)| \le H - 1$.
4. *First contact.* Let $\ell_{i,t}$ meet $\lambda$, and let $\delta_0$ be the least $\delta$ with $\ell_{i,t}(\delta) \le \lambda(\delta)$; it exists because the set of such $\delta$ is closed and nonempty. By step 3, $(i, t) \notin \hat L(\delta_0)$, because it meets $\lambda$ at a point $\ge \delta_0$.
   - If $\delta_0 = 0$, no higher line of state $i$ is $\le \lambda(0)$ at $0$, so $t = c_i(0) - 1$. This leaves at most one line per state, at most $n$ lines in all.
   - If $\delta_0 > 0$, then $t \ge 1$, since $\ell_{i,0}(0) = 0 \le \lambda(0)$. So $(i, t - 1) \in \hat L(\delta_0)$. It is not in $\hat L(\delta)$ for any $\delta < \delta_0$: a witness $\ell_{i,t''}$ with $t'' \ge t$ at a point $\delta' < \delta_0$ cannot have $t'' = t$, by the choice of $\delta_0$. For $t'' > t$, step 2 would put $\ell_{i,t}$ strictly below $\lambda$ on $[\delta', 1]$, contrary to $\ell_{i,t}(\delta) > \lambda(\delta)$ for $\delta \in [\delta', \delta_0)$. Hence $(i, t - 1) \in \hat L(1) \setminus \hat L(0)$, and $(i, t) \mapsto (i, t - 1)$ is injective. So there are at most $|\hat L(1)| - |\hat L(0)| \le (H - 1) - (H - n) = n - 1$ such lines.

   Together, at most $2n - 1$ seat lines meet $\lambda$.
5. *The level identity.* A seat line that never meets $\lambda$ lies strictly below or strictly above it on all of $[0, 1]$, by continuity. At each $\delta$ the $k$ lines strictly below throughout take values $< \lambda(\delta)$, and the lines strictly above throughout take values $> \lambda(\delta)$. So, among the values of the lines in $F$:
   - at most $H - 1 - k$ are $< \lambda(\delta)$;
   - at least $H - k$ are $\le \lambda(\delta)$.

   Hence $1 \le H - k \le |F|$ and $\lambda^F_{H - k}(\delta) = \lambda(\delta)$.
6. *Vertices.* Two seat lines that differ as functions meet in at most one point, so $\lambda^F_{H - k}$ has finitely many vertices. Two different seat lines that meet on $\lambda$ at $\delta$ both belong to $F$, so every vertex of $\lambda$ in $(0, 1)$ is a vertex of $\lambda^F_{H - k}$. By the result on breaking points and vertices, every breaking point in $(0, 1)$ is such a vertex.

## Depends on

- [Apportionment instance](apportionment-instance.md)
- [Breaking points](breaking-points.md)
- [Seat lines and the threshold of an apportionment instance](seat-lines-and-the-threshold-of-an-apportionment-instance.md)

## Proof depends on

- [Breaking points are vertices of the threshold](breaking-points-are-vertices-of-the-threshold.md)

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>. Section 3.4 (Theorem 1, p. 8) and the proof of its upper bound (pp. 10–11).
