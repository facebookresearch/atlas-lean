# Iterates of the Maximum Nim map $h_k$ tend to infinity

Let $k$ be a natural
number and let $h_k$ be the map $x \mapsto x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers.
For every natural number $x_0$, the iterates $h_k^p(x_0)$ tend to infinity as $p \to \infty$.
The source states this for $k \ge 2$; since $h_k(x) \ge x + 1$ for every $k$, the cases $k \le 1$
(where Lean's natural-number division gives $\lfloor x/0 \rfloor = 0$) are included here.

## Sources

- Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*, INTEGERS 24 (2024), Article G5, Lemma 6(iii).
