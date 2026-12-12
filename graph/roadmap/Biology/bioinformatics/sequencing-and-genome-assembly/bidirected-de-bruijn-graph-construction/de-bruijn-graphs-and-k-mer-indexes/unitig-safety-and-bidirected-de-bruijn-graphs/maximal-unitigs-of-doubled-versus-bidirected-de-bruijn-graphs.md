# Maximal unitigs of doubled versus bidirected de Bruijn graphs

Let $\Sigma$ be a linearly ordered alphabet, not necessarily finite, and let $c : \Sigma \to \Sigma$ be a complement with $c(c(a)) = a$ and $c(a) \neq a$ for every letter $a$. Words are finite sequences of letters, compared in the lexicographic order induced by the order of $\Sigma$ (a proper prefix comes first). The reverse complement $\bar x$ of a word $x = a_1 \cdots a_m$ is $c(a_m) \cdots c(a_1)$; for a word $x$, $\mathrm{pre}(x)$ drops its last letter and $\mathrm{suf}(x)$ drops its first letter. For a bit $s \in \{0, 1\}$, $\mathrm{orient}(x, 0) = x$ and $\mathrm{orient}(x, 1) = \bar x$.

Let $k$ be odd and let $K$ be a finite set of words, each of length $k$, that is canonical: $x \le \bar x$ for every $x \in K$.

**Spelling.** The spelling of a finite sequence of words $(y_0, \dots, y_n)$ is $y_0$ followed by the last letter of each of $y_1, \dots, y_n$, an empty word adding no letter; the empty sequence spells the empty word. The spelling of a finite sequence of word-and-bit pairs $((y_0, b_0), \dots, (y_n, b_n))$ is the spelling of $(\mathrm{orient}(y_0, b_0), \dots, \mathrm{orient}(y_n, b_n))$.

**The doubled graph.** $G_{\mathrm{dbl}}(K)$ has the vertices $K \cup \bar K$, where $\bar K = \{\bar x : x \in K\}$, and an edge $x \to y$ whenever $\mathrm{suf}(x) = \mathrm{pre}(y)$, self-loops included; out-degrees and in-degrees count these edges. A unitig of $G_{\mathrm{dbl}}(K)$ is a nonempty sequence $(x_0, \dots, x_n)$ of pairwise distinct vertices such that, for $1 \le i \le n$, $x_{i-1} \to x_i$ is an edge, $x_{i-1}$ has out-degree $1$ and $x_i$ has in-degree $1$. It is maximal when no vertex $x$ makes $(x, x_0, \dots, x_n)$ or $(x_0, \dots, x_n, x)$ a unitig: it admits no one-step extension. It is palindromic when its spelling equals its own reverse complement. A circular unitig is a unitig $(x_0, \dots, x_n)$, $n = 0$ included, for which $x_n \to x_0$ is also an edge with $x_n$ of out-degree $1$ and $x_0$ of in-degree $1$.

**The bidirected graph.** $G_{\mathrm{bid}}(K)$ has the vertex sides $(u, s)$ with $u \in K$ and $s \in \{0, 1\}$. An edge is an unordered pair $\{p, q\}$ of vertex sides, $p = q$ allowed, such that in at least one order, say $p = (u_0, s_0)$ and $q = (u_1, s_1)$, $\mathrm{suf}(\mathrm{orient}(u_0, 1 - s_0)) = \mathrm{pre}(\mathrm{orient}(u_1, s_1))$. An edge $\{p, p\}$ is an inverted loop. The degree $d(p)$ of a side $p$ is the number of edges containing $p$, an inverted loop at $p$ counting twice. The inverted loop at $p$ is lonely when it is the only edge containing $p$.

A walk is a nonempty sequence $t = ((u_0, s_0), \dots, (u_n, s_n))$ of vertex sides such that $\{(u_{i-1}, 1 - s_{i-1}), (u_i, s_i)\}$ is an edge for $1 \le i \le n$. Its first endpoint side is $(u_0, s_0)$ and its last endpoint side is $(u_n, 1 - s_n)$; its reversal is $\mathrm{rev}(t) = ((u_n, 1 - s_n), \dots, (u_0, 1 - s_0))$. A unitig of $G_{\mathrm{bid}}(K)$ is a walk whose terms are pairwise distinct, with $d(u_i, 1 - s_i) = 1$ for $0 \le i < n$ and $d(u_i, s_i) = 1$ for $0 < i \le n$. It is maximal when no vertex side $p$ makes $(p, (u_0, s_0), \dots, (u_n, s_n))$ or $((u_0, s_0), \dots, (u_n, s_n), p)$ a unitig.

**The maps.** The walk map $F_W$ sends a finite sequence of words $(x_0, \dots, x_n)$ to $(F(x_0), \dots, F(x_n))$, where $F(x) = (x, 0)$ if $x \le \bar x$ and $F(x) = (\bar x, 1)$ otherwise, so that $\mathrm{orient}(F(x)) = x$. The map $\mathrm{head}$ sends a sequence $w = (x_0, \dots, x_n)$ of $n + 1$ words to $F_W(x_0, \dots, x_{m-1})$ with $m = \lfloor (n + 1)/2 \rfloor$, the walk map of its first half.

**The classes.** $D_{\text{non-pal}}$ and $D_{\text{pal}}$ are the nonpalindromic and the palindromic maximal unitigs of $G_{\mathrm{dbl}}(K)$. Among the maximal unitigs of $G_{\mathrm{bid}}(K)$, $B_{\text{no-loop}}$ consists of those with a lonely inverted loop at neither endpoint side, $B_{\text{first-loop}}$ of those with one at the first endpoint side but not at the last, and $B_{\text{last-loop}}$ of those with one at the last endpoint side but not at the first. A maximal unitig with lonely inverted loops at both endpoint sides lies in none of the three classes.

**Theorem.** Suppose that $G_{\mathrm{dbl}}(K)$ has no circular unitig. Then:

1. for every finite sequence of words $w$, of any lengths, $F_W(w)$ has the same spelling as $w$;
2. $F_W$ is a bijection from $D_{\text{non-pal}}$ onto $B_{\text{no-loop}}$;
3. $\mathrm{rev}$ is a bijection from $B_{\text{last-loop}}$ onto $B_{\text{first-loop}}$;
4. $\mathrm{head}$ is a bijection from $D_{\text{pal}}$ onto $B_{\text{last-loop}}$.

## Remarks

The declaration `bijOn_walkMap_of_forall_tail_ne` proves that, under the hypotheses of the theorem above, if moreover no word $x$ of $K \cup \bar K$ has $\mathrm{suf}(x) = \overline{\mathrm{suf}(x)}$, then $F_W$ is a bijection from the maximal unitigs of $G_{\mathrm{dbl}}(K)$ onto the maximal unitigs of $G_{\mathrm{bid}}(K)$.

## Sources

- A. Rahman, P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, <https://doi.org/10.1101/gr.276601.122>, PMCID PMC9528984: Methods (Preliminaries; The relationship between the doubled dBG and the bidirected dBG), Theorem 2, Corollary 2 and the Discussion; Supplemental Material, Appendix B (Lemmas B.9–B.12 and Section B.4, the proof of Theorem 2).
