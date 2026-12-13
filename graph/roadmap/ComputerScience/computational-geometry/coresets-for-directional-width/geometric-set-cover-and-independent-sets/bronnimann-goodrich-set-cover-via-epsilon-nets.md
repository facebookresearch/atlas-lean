# Brönnimann–Goodrich set cover via ε-nets

If weighted (1/r)-nets of size s(r) can be found and a range missed by a candidate set can be reported, iterative weight doubling finds a hitting set of size at most s(4c), where c is the optimum; for explicitly given systems of VC-dimension d this gives hitting sets of size O(dc log(2dc)), and dually set covers.

**Theorem (Brönnimann and Goodrich, 1995).** Let $X$ be a finite set with $n = |X| \ge 1$ and $\mathcal{R}$ a finite family of nonempty subsets of $X$. A *hitting set* is $H \subseteq X$ meeting every member of $\mathcal{R}$; let $c$ be the minimum size of a hitting set ($c = 0$ exactly when $\mathcal{R} = \emptyset$; a family containing the empty set has no hitting set and is excluded). For $w : X \to (0, \infty)$ and real $r \ge 1$, a *$(1/r)$-net* is a set $N \subseteq X$ meeting every $R \in \mathcal{R}$ with $w(R) \ge w(X)/r$. Let $s : [1, \infty) \to [1, \infty)$ be nondecreasing, and assume a *net finder* that, for every $r \ge 1$ and every weight function with values in $\{1, 2, 4, \ldots\}$, returns a $(1/r)$-net of size at most $s(r)$, and a *verifier* that, given $H \subseteq X$, either certifies that $H$ is a hitting set or returns a member of $\mathcal{R}$ disjoint from $H$.

(i) There is a deterministic algorithm that outputs $\emptyset$ if $c = 0$ and otherwise a hitting set of size at most $s(4c)$, using $O(c \log(2n/c))$ calls to the net finder (each with $r < 4c$) and to the verifier, and $O(n)$ further operations on integers of $O(\log n)$ bits per call.

(ii) If $\mathcal{R}$ has VC-dimension $d \ge 1$ and is given explicitly as a list of subsets, both oracles can be implemented in deterministic polynomial time with $s(r) = O(d r \log(2dr))$, so a hitting set of size $O(d c \log(2dc))$ is computable in polynomial time. For set cover of a finite ground set $U$ by a family $\mathcal{S}$, apply this to the dual system (elements: the members of $\mathcal{S}$; ranges: for each $u \in U$ the members containing $u$): a cover of size $O(d^* c \log(2 d^* c))$ results, where $c$ is now the minimum cover size and $d^* \ge 1$ the VC-dimension of the dual system.

## Expansion

Proof of (i). First ask the verifier about $\emptyset$; this settles $c = 0$. For a guess $c' = 1, 2, 4, \ldots$ start with unit weights and repeat: obtain a $(1/(2c'))$-net $N$; if the verifier accepts $N$, output it; otherwise it returns $R$ with $R \cap N = \emptyset$, hence $w(R) < w(X)/(2c')$, and the weights of the points of $R$ are doubled. If a hitting set $H$ with $|H| = h \le c'$ exists, after $k$ doublings $w(X) \le n (1 + 1/(2c'))^k \le n e^{k/(2h)}$, while every returned range meets $H$, so by convexity $w(H) \ge h\, 2^{k/h}$; from $w(H) \le w(X)$ we get $k (\ln 2 - 1/2) \le h \ln(n/h)$, i.e. $k \le 4 h \log_2(n/h)$. Abandon the guess $c'$ after $K(c') = \max_{1 \le h \le c'} \lfloor 4h \log_2(n/h) \rfloor$ doublings; this cannot happen once $c' \ge c$. The first successful guess satisfies $c' < 2c$, so the output has size at most $s(2c') \le s(4c)$. Since $h \log(n/h)$ increases for $h \le n/e$, the guesses with $c' \le n/e$ cost a geometric sum $O(c \log(2n/c))$, and the at most three guesses with $n/e < c' < 2n$ cost $O(n) = O(c)$ each (then $c > n/(2e)$); this cap replaces the source's per-guess bound $4c' \log(n/c')$, which can be too small when $c' > c$ is close to $n$. Weights stay powers of two below $n^{4}$.

For (ii), a weighted range space of VC-dimension $d$ has $(1/r)$-nets of size $O(dr \log(2dr))$ by the $\varepsilon$-net theorem applied to the weight distribution; for an explicitly listed system the source implements the net finder deterministically by the net constructions of Matoušek and of Chazelle and Matoušek, reducing weights to multiplicities, and the verifier by scanning the list. The set-cover version uses the dual VC-dimension because the ranges of the dual system are indexed by the points of $U$.

Key unstated prerequisites needed before this node is ready for formalization:

- Weighted $\varepsilon$-nets of range spaces and their existence for VC-dimension $d$
- The weight-doubling (multiplicative-weights) potential argument with the convexity bound $w(H) \ge h\, 2^{k/h}$
- Duality between hitting set and set cover, and the dual VC-dimension
- Deterministic construction of $\varepsilon$-nets for explicitly given set systems of bounded VC-dimension

## Depends on

- [ε-net and ε-sample of a range space](../../epsilon-nets-and-epsilon-samples/epsilon-net.md)

## Proof depends on

- [ε-net and ε-sample of a range space](../../epsilon-nets-and-epsilon-samples/epsilon-net.md)
- [ε-net theorem](../../epsilon-nets-and-epsilon-samples/epsilon-net-theorem.md)

## Sources

- H. Brönnimann and M. T. Goodrich, "Almost optimal set covers in finite VC-dimension", *Discrete & Computational Geometry* 14 (1995), 463–479, [https://doi.org/10.1007/bf02570718](https://doi.org/10.1007/bf02570718) (Definition 3.1 and Theorem 3.2 with Lemma 3.4 and Section 3.3 for (i); Corollary 3.3, Section 3.2 and Remarks (1), (2) and (4) after it for (ii)).
