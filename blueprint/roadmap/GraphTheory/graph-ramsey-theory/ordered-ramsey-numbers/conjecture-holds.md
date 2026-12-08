# The order-robust ordered Ramsey conjecture, as a statement

There are a real number $c > 0$ and a
natural number $N_0$ such that for every $n \ge N_0$ there is a $100$-regular simple graph $H$ on
$\{0, \dots, n - 1\}$ such that $r_<(H, \lt _H) \ge n^{1+c}$ for every strict total order $\lt _H$ on
its vertices. Here $r_<(H, \lt _H)$ is the least $N$ such that every red/blue colouring of the edges
of the complete graph on $\{0, \dots, N - 1\}$ with its natural order contains a monochromatic
copy of $H$ (not necessarily induced) under an injective map sending $\lt _H$ into the natural
order, and $0$ if there is no such $N$.

Balko, Jelínek and Valtr prove that for every $d \ge 3$ almost every $d$-regular $n$-vertex
graph has ordered Ramsey number at least $n^{3/2-1/d}/(4 \log n \log \log n)$ under every vertex
ordering; for $d = 100$ this exceeds $n^{1+c}$ for any $c < 49/100$ and all large $n$.

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The theorem of Balko, Jelínek and Valtr described above is published as M. Balko, V. Jelínek and P.
Valtr, On ordered Ramsey numbers of bounded-degree graphs, J. Combin. Theory Ser. B 134 (2019),
179–202, doi 10.1016/j.jctb.2018.06.002.

## Sources

- M. Balko, V. Jelínek and P. Valtr, On ordered Ramsey numbers of bounded-degree graphs, arXiv:1606.05628, https://arxiv.org/abs/1606.05628.
