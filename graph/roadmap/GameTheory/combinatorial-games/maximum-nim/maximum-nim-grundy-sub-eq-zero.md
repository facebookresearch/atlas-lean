# Floor-rule Maximum Nim: positions below k have Grundy number zero

For every natural number $k$ and every natural number $j$ with $1 \le j \le k$ (so $k \ge 1$), a pile of $k - j$ stones has
Grundy number $0$ in Maximum Nim with rule function $f(y) = \lfloor y/k \rfloor$.

## Sources

- Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*, INTEGERS 24 (2024), Article G5, Lemma 3(iii).

The source assumes $k \ge 2$; the case $k = 1$ ($j = 1$, empty pile) is derived here.
