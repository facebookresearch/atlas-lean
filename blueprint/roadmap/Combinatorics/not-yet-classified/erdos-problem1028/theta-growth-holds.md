# Theta Growth holds

For $n \ge 1$, a colouring of the pairs of $\{1,\dots,n\}$ is a function $f$ giving each pair $x < y$ a value $f(x,y) \in \{-1, 1\}$; the imbalance of a set $X \subseteq \{1,\dots,n\}$ under $f$ is $\bigl|\sum_{x,y \in X,\ x<y} f(x,y)\bigr|$. Let $H(n)$ be the minimum, over all colourings $f$, of the largest imbalance of a subset $X \subseteq \{1,\dots,n\}$. Then $H(n)$ grows like $n^{3/2}$: there are constants $c, C > 0$ with

$$c\,n^{3/2} \le H(n) \le C\,n^{3/2}$$

for all sufficiently large $n$. The upper bound is due to Erdős, and the lower bound to Erdős and Spencer.

## Remarks

The erdosproblems database (Erdős Problem #1028) defines $H(n)=\min_f \max_{X\subseteq \{1,\ldots,n\}} \left\lvert \sum_{x\neq y\in X} f(x,y)\right\rvert$, "where $f$ ranges over all functions $f:X^2\to \{-1,1\}$", and states that "Erdős [Er63d] proved $\frac{n}{4}\leq H(n) \ll n^{3/2}$. Erdős and Spencer [ErSp71] proved that $H(n)\gg n^{3/2}$." Erdős prints $n/4 \le H(n) < C_4 n^{3/2}$ as Theorem II (Mat. Lapok 14 (1963), p. 31), as the database restates it (with $\ll$); its lower bound fails at $n = 1$ and $n = 5$ (see the Expansion), and holds for all sufficiently large $n$. Erdős and Spencer state the problem over unordered pairs: their $H_2(n)$ is the minimum, over colourings of the $2$-element subsets of $\{1,\dots,n\}$, of the largest absolute sum over the $2$-element subsets of a set. Derived here, not stated in the source: summed over ordered pairs $x \ne y$, as the database writes it, the sum vanishes for every $X$ when $f(x,y) = -f(y,x)$, so the database's definition is read over unordered pairs.

Erdős and Spencer write "Erdös [1] showed $n/4 \le H_2(n) \le cn^{3/2}$" (Section 1, pp. 379–380), with [1] Erdős's 1963 paper; that lower bound also fails at $n = 1$ and $n = 5$ (see the Expansion). They prove that for $k \ge 1$ and $n$ sufficiently large, $c_k n^{(k+1)/2} \le H_k(n) \le c_k' n^{(k+1)/2}$, with positive absolute constants $c_k$ and $c_k'$; $H$ above is their $H_2$, the case $k = 2$, with the exponent $3/2$.

As of 7 December 2026, the database entry for Problem 1028 (teorth/erdosproblems, `data/problems.yaml` at commit `bfc2381f`) records the status "solved (Lean)", last updated 2026-01-19, for the problem as a whole, which erdosproblems.com/1028 states as "Estimate $H(n)$."; the formal-conjectures file `ErdosProblems/1028.lean` at commit `62f56e8e` tags this statement `research solved`, with `formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1028.lean"`.

## Expansion

Derived here, not stated in the source: $H(5) = 1$. Colour the five edges of the cycle $1,2,3,4,5$ with $+1$ and the five other pairs, which form the cycle $1,3,5,2,4$, with $-1$. A set of two points has imbalance $1$. A set of three points spans at most two edges of either cycle, since neither contains a triangle, so its three pairs carry two values of one sign and one of the other, and its imbalance is $1$. A set of four points spans a path of three edges of each cycle, and the whole set spans five edges of each, so their imbalances are $0$. Hence $H(5) \le 1$, and $H(5) \ge 1$ since any two points have imbalance $1$; and $H(5) = 1 < 5/4$. Also $H(1) = 0 < 1/4$, since a single point spans no pair, and an exhaustive search over all colourings gives $H(n) = 0, 0, 1, 1, 1, 1, 3$ for $n = 0, \dots, 6$. So the lower bound $n/4 \le H(n)$ of Theorem II, which Erdős and Spencer also give as $n/4 \le H_2(n)$, fails at $n = 1$ and $n = 5$. The lower bound $c\,n^{3/2} \le H(n)$ holds from some $n_0$ on, and gives $n/4 \le H(n)$ once $n \ge n_0$ and $n \ge (4c)^{-2}$, so $n/4 \le H(n)$ holds for all sufficiently large $n$.

## Sources

- P. Erdős, "On combinatorial problems concerning a theorem of Ramsey and van der Waerden", Matematikai Lapok 14 (1963), 29–37 (in Hungarian): Theorem II, p. 31; the reference [Er63d] of Erdős Problem #1028.
- P. Erdős and J. Spencer, "Imbalances in $k$-colorations", Networks 1 (1971/72), no. 4, 379–385, <https://doi.org/10.1002/net.3230010407>: Section 1 (pp. 379–380) and its Theorem.
- T. F. Bloom, Erdős Problem #1028, <https://www.erdosproblems.com/1028>, accessed 2026-12-06: the definition of $H(n)$ and the bounds credited to Erdős and to Erdős and Spencer.
- Erdős problem database, teorth/erdosproblems, `data/problems.yaml` at commit `bfc2381fd7300aad307d8899f26c81c616edbec8`, entry 1028, <https://github.com/teorth/erdosproblems/blob/bfc2381fd7300aad307d8899f26c81c616edbec8/data/problems.yaml>.
- Formal Conjectures, `FormalConjectures/ErdosProblems/1028.lean`, <https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean>.
