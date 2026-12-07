# Signpost sequences, rounding rules and the divisor apportionment set

A *signpost sequence* is a sequence $s(1), s(2), \dots$ of reals with $s(n) \in [n - 1, n]$ for every $n \ge 1$, such that there are no $n \ge 1$ and $m \ge 2$ with $s(n) = n$ and $s(m) = m - 1$; set $s(0) = 0$. It is *pervious* if $s(1) > 0$ and *impervious* if $s(1) = 0$. Its *rounding rule* maps $t \ge 0$ to a set of one or two natural numbers: $[\![0]\!] = \{0\}$ and $[\![t]\!] = \{n \in \mathbb{N} : s(n) \le t \le s(n + 1)\}$ for $t > 0$.

Let $v = (v_1, \dots, v_\ell) \in [0, \infty)^\ell$, $v \ne 0$, be a weight vector with support $\mathrm{supp}(v) = \{j : v_j > 0\}$. Let $\mathbb{N}^\ell_v$ be the set of $x \in \mathbb{N}^\ell$ with $\mathrm{supp}(x) \subseteq \mathrm{supp}(v)$ if $s(1) > 0$, and with $\mathrm{supp}(x) = \mathrm{supp}(v)$ if $s(1) = 0$. For a house size $h \in \mathbb{N}$ with $h \ge 0$ in the pervious case and $h \ge \#\mathrm{supp}(v)$ in the impervious case, $x \in \mathbb{N}^\ell_v$ is *feasible* if $x_1 + \dots + x_\ell = h$. The *apportionment set* is

$$A_v(h) = \{x \in \mathbb{N}^\ell : x_1 + \dots + x_\ell = h \text{ and there is } \mu > 0 \text{ with } x_j \in [\![\mu v_j]\!] \text{ for all } j\}.$$

A feasible $x$ satisfies the *max–min inequality* if $\max_{j \in \mathrm{supp}(v)} s(x_j)/v_j \le \min_{j \in \mathrm{supp}(v)} s(x_j + 1)/v_j$. The *goal function* is $F_v(x) = \prod_{j \in \mathrm{supp}(v)} \prod_{n \le x_j,\ s(n) > 0} s(n)/v_j$ on $\mathbb{N}^\ell_v$, an empty product being $1$.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- N. Gaffke and F. Pukelsheim, "Divisor methods for proportional representation systems: An optimization approach to vector and matrix apportionment problems", *Mathematical Social Sciences* 56 (2008), 166–184, <https://doi.org/10.1016/j.mathsocsci.2008.01.004>; published version, deposited on F. Pukelsheim's University of Augsburg page: <https://www.math.uni-augsburg.de/htdocs/emeriti/pukelsheim/2008b.pdf>. Sections 2–5 (signpost sequences and rounding rules, vector problems and the house size assumption, the apportionment set and the max–min inequality, the goal function of problem (V)).
