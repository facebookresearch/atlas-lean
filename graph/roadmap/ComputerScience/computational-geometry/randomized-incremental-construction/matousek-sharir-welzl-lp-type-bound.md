# Matoušek–Sharir–Welzl subexponential bound for linear programming

A simple randomized algorithm solves linear programs, and more generally basis-regular LP-type problems, with an expected number of primitive steps that is subexponential in the dimension.

**Theorem (Matoušek, Sharir and Welzl, 1996).** An *LP-type problem* is a pair $(H, w)$ with $H$ finite and $w : 2^H \to W$ a map into a linearly ordered set $W$ with least element $-\infty$ such that for all $F \subseteq G \subseteq H$: (monotonicity) $w(F) \le w(G)$; (locality) if $-\infty < w(F) = w(G)$, then for every $h \in H$, $w(G) < w(G \cup \{h\})$ implies $w(F) < w(F \cup \{h\})$. A *basis* is a set $B \subseteq H$ with $-\infty < w(B)$ and $w(B') < w(B)$ for every proper subset $B' \subsetneq B$; the *combinatorial dimension* $\delta$ is the maximum size of a basis; the problem is *basis-regular* if for every basis $B$ with $|B| = \delta$ and every $h \in H$ every basis of $B \cup \{h\}$ has exactly $\delta$ elements. The algorithm accesses the problem only through *violation tests* (for a basis $B$ and $h \in H$: is $w(B) < w(B \cup \{h\})$?) and *basis computations* (return a basis of $B \cup \{h\}$). (i) Given a basis-regular LP-type problem with $|H| = n$, combinatorial dimension $\delta \ge 1$ and an initial basis $B_0 \subseteq H$ with $|B_0| = \delta$, the randomized algorithm SUBEX-lp returns a basis of $H$ after an expected number of violation tests and basis computations at most

$$
\exp\Bigl(2\sqrt{\delta \ln^{+}\bigl((n - \delta)/\sqrt{\delta}\bigr)} + O\bigl(\sqrt{\delta} + \ln n\bigr)\Bigr), \qquad \ln^{+} t = \max\{\ln t, 0\},\ \ln^{+} 0 = 0,
$$

where the constants in the $O(\cdot)$ terms are absolute. (ii) For a set $H$ of $n \ge 1$ closed halfspaces in $\mathbb{R}^d$ such that $F = \mathbb{R}^d_{\ge 0} \cap \bigcap H$ is nonempty, the lexicographically smallest point of $F$ (which exists) is computed with an expected number of arithmetic operations, in the unit-cost real RAM, at most $\min\{O(d^2 2^d n),\ \exp(2\sqrt{d \ln^{+}(n/\sqrt{d})} + O(\sqrt{d} + \ln n))\}$. All expectations are over the algorithm's random choices, for every input.

Linear programming fits (i) with ground set $H \cup H_{+}$, where $H_{+}$ is the set of the $d$ nonnegativity constraints, $W = \mathbb{R}^d \cup \{\pm\infty\}$ ordered lexicographically, $w(G)$ the lexicographically smallest point of $\bigcap G$ ($+\infty$ if it is empty, $-\infty$ if it has no smallest point), combinatorial dimension $d$ (basis-regular on feasible programs), and $H_{+}$ as initial basis; a violation test costs $O(d)$ and a basis computation $O(d^2)$ operations, and the bound $O(d^2 2^d n)$ comes from the simpler estimate of at most $2^{\delta}(n - \delta)$ primitive operations, which needs no basis regularity. Infeasible programs are handled by the standard device of one extra variable and one extra constraint. Combined with Clarkson's algorithm, whose small subproblems are solved by this one, the expected number of operations becomes $O(d^2 n + e^{O(\sqrt{d \log d})})$.

## Expansion

SUBEX-lp$(H, C)$, for a candidate basis $C \subseteq H$, returns $C$ if $H = C$; otherwise it removes a random $h \in H \setminus C$, computes $B = \mathrm{SUBEX}(H \setminus \{h\}, C)$, and returns $B$ unless $h$ violates $B$, in which case it returns $\mathrm{SUBEX}(H, \mathrm{basis}(B, h))$. The second call happens only when $h$ is extreme ($w(H \setminus \{h\}) < w(H)$), and the *hidden dimension* of $(H, C)$, namely $\delta$ minus the number of constraints contained in every basis $B \subseteq H$ with $w(B) \ge w(C)$ (Lemma 2), drops by at least $i$ when the $i$-th such constraint is chosen. This gives the recurrence $b_k(n) \le b_k(n-1) + \frac{1}{n - \delta}\sum_{i=1}^{\min(n-\delta, k)} (1 + b_{k-i}(n))$ for the expected number of basis computations, and a similar one for violation tests, with $t_k(n) \le (n - \delta)(1 + b_k(n))$. Simple induction gives $2^k(n - \delta)$; a generating-function analysis of the extremal recurrence $f(k, n)$ gives $f(k, n) \le \exp(2\sqrt{k \ln(n/\sqrt{k})} + O(\sqrt{k} + \ln n))$ for $\sqrt{k} \le n \le e^{k/4}\sqrt{k}$, the bound $e^{O(\sqrt{k})}$ for $n$ below $\sqrt{k}$, and the simple bound for larger $n$ (Lemma 5).

Key unstated prerequisites needed before this node is ready for formalization:

- LP-type problems, bases, violation tests and basis computations; linear programming as a basis-regular LP-type problem of combinatorial dimension d
- Hidden dimension and its monotone decrease along the recursion (Lemma 2)
- Generating-function solution of the recurrence for the expected number of basis computations (Lemma 5)

## Depends on

None.

## Proof depends on

- [Seidel's algorithm in fixed dimension](../low-dimensional-linear-programming/seidel-s-algorithm-in-fixed-dimension.md)

## Sources

- J. Matoušek, M. Sharir and E. Welzl, "A subexponential bound for linear programming", *Algorithmica* 16 (1996), 498–516, [https://doi.org/10.1007/bf01940877](https://doi.org/10.1007/bf01940877) (Theorem 3, Corollary 4, Lemma 5 and Theorem 8).
