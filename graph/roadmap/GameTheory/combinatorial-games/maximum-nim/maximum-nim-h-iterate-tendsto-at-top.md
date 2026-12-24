# Iterates of the Maximum Nim map $h_k$ tend to infinity

Let $k$ be a natural
number and let $h_k$ be the map $x \mapsto x + \lfloor x/(k-1) \rfloor + 1$ on the natural numbers.
For every natural number $x_0$, the iterates $h_k^p(x_0)$ tend to infinity as $p \to \infty$.
The source states this for $k \ge 2$; since $h_k(x) \ge x + 1$ for every $k$, the cases $k \le 1$
are included here. For $k = 0$ or $1$, natural-number subtraction truncates $k - 1$ to $0$, and
Lean's natural-number division gives $\lfloor x/0 \rfloor = 0$, so $h_k(x) = x + 1$.

## Sources

- Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*, INTEGERS 24 (2024), Article G5, Lemma 6(iii).
