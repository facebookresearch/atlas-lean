# Fragment filtering for approximate circular string matching

Let $x = x[0..m-1]$ be a
pattern of length $m \ge 1$ over a finite alphabet $\alpha$ of size $\sigma$, and let $k$ be a
natural number. Write $x' = x[0..m-1]\,x[0..m-2]$ for the doubled pattern, of length $2m - 1$,
$x^s = x[s..m-1]\,x[0..s-1]$ ($0 \le s < m$) for the rotations of $x$, and $u \equiv_k v$ when
the strings $u$ and $v$ have the same length and differ in at most $k$ positions. Let
$c_i = \lfloor i(2m-1)/(2k+4) \rfloor$ for $0 \le i \le 2k + 4$, and let $\ell_i = c_{i+1} - c_i$
be the length of the fragment $x'[c_i..c_{i+1}-1]$ for $0 \le i < 2k + 4$. Then:

1. (Fact 1) every rotation $x^s$ is a factor of $x'$, and every factor of $x'$ of length $m$ is a
   rotation $x^s$ for some $0 \le s < m$;
2. (Lemma 1) if cut points $0 = d_0, d_1, d_2, d_3, d_4 = 2m - 1$ cut $x'$ into $4$ consecutive
   fragments $x'[d_i..d_{i+1}-1]$, each of length $\lfloor (2m-1)/4 \rfloor$ or
   $\lceil (2m-1)/4 \rceil$ in any order, then every factor $x'[s..s+m-1]$ of length $m$
   contains one of them ($s \le d_i$ and $d_{i+1} \le s + m$ for some $i < 4$), which is then a
   factor of the rotation $x^s$;
3. (Lemma 2) if a string $y = y_0 y_1 \cdots y_k$ is the concatenation of $k + 1$ non-empty
   strings and $z \equiv_k y$, then for some $i \le k$ the block $y_i$, which starts at position
   $j = |y_0 \cdots y_{i-1}|$ of $y$, occurs in $z$ at position $j$;
4. (Lemma 3) the $2k + 4$ fragments $x'[c_i..c_{i+1}-1]$, $0 \le i < 2k + 4$, partition $x'$,
   each has length $\lfloor (2m-1)/(2k+4) \rfloor$ or $\lceil (2m-1)/(2k+4) \rceil$, and every
   factor $x'[s..s+m-1]$ of length $m$ contains at least $k + 1$ of them: $s \le c_i$ and
   $c_{i+1} \le s + m$ for at least $k + 1$ indices $i < 2k + 4$;
5. Lemma 3 can fail when the two lengths are arranged otherwise: for $m = 8$ and $k = 3$, the
   $2k + 4 = 10$ lengths $2, 2, 2, 2, 2, 1, 1, 1, 1, 1$, each $\lfloor 15/10 \rfloor = 1$ or
   $\lceil 15/10 \rceil = 2$ and with sum $2m - 1 = 15$, cut $x'$ into consecutive fragments of
   which the factor $x'[1..8]$ contains only $3 < k + 1$;
6. (the filter) if a text $t$ has a factor $t[p..p+m-1] \equiv_k x^s$ with $0 \le s < m$, then
   for some $i < 2k + 4$ the fragment $x'[c_i..c_{i+1}-1]$ lies in $x'[s..s+m-1]$
   ($s \le c_i$ and $c_{i+1} \le s + m$) and occurs in $t$ at position $p + c_i - s$;
7. for a uniformly random text of length $n$, each of the $\sigma^n$ texts being equally likely,
   the expected number of pairs $(i, q)$ with $0 \le i < 2k + 4$ and $0 \le q \le n$ such that
   the fragment $x'[c_i..c_{i+1}-1]$ occurs in the text at position $q$ is
   $\sum_{i < 2k+4} (n + 1 - \ell_i)/\sigma^{\ell_i}$, where $n + 1 - \ell_i$ is read as $0$ when
   $\ell_i > n$, and it is at most $(2k + 4)(n + 1)/\sigma^{\lfloor (2m-1)/(2k+4) \rfloor}$.

The source states Lemma 3 for any arrangement of the two fragment lengths, which item 5 shows to
fail for containment in the factor; item 4 proves it for the evenly spread cut points. Item 7
gives exactly the expected number of fragment occurrences, which the source counts as
$(2k+4)n/\sigma^{(2m-1)/(2k+4)}$.

All $2k + 4$ fragments are non-empty exactly when $k + 3 \le m$ (`forall_fragment_ne_nil_iff`).
Otherwise some of them are empty. An empty fragment occurs at every position of every text, so it
counts in items 4 and 7, and when one lies in $x'[s..s+m-1]$, item 6 holds through it whatever $t$
is.

## Sources

- C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular string matching", Algorithms for Molecular Biology 9 (2014) 9, Fact 1, Lemmas 1–3 and the proof of Theorem 2, <https://doi.org/10.1186/1748-7188-9-9>.
