# Golden-ratio formula for Wythoff's game with terminal positions up to total 4

Let
$\varphi$ be the golden ratio. Let $a_n$ be the least natural number greater than $4$ that
differs from $a_i$ and $b_i$ for all $i < n$, and let $b_n = a_n + n + 5$. Then there is a
Fibonacci-automatic sequence $g_4 : \mathbb{N} \to \mathbb{N}$ with $g_4(n) \le 2$ for all $n$
such that, for every $n \ge 0$, $a_n = \lfloor (n + 2)\varphi \rfloor + g_4(n + 1)$ and
$b_n = \lfloor (n + 2)\varphi^2 \rfloor + g_4(n + 1) + 3$.

Here $(a_n, b_n)$ are the mex pairs of $K^4$, Wythoff's game in which every position $(x, y)$
with $x + y \le 4$ is terminal; by Theorem 17 of the source they are its non-terminal
P-positions with $a_n < b_n$.

## Remarks

The source's claims beyond the statement above.

Renard and Rigo (§3.3, p. 14) choose a particular sequence $g_4$. They iterate a morphism $\mu_4$ on an alphabet of 18 letters starting with the letter $0$, whose image is $\mu_4(0)=01$. They then apply a coding $\rho_4$ that assigns each letter a value in $\{0,1,2\}$. The complete tables for both maps are on p. 14 and are omitted here.

In the resulting word $\rho_4(\mu_4^\omega(0))$, the letter at position $n$, counting from zero, is $g_4(n)$. The printed word starts with $g_4(0)=1$, while formula (4) uses $g_4(n+1)$ for the pair of index $n$. Renard and Rigo’s Theorem 14 (p. 15) gives the characterization in (4) for this choice of sequence.

## Sources

- Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, [§3.3, equation (4) and Theorem 14, pp. 14–15](https://cs.uwaterloo.ca/journals/JIS/VOL29/Rigo/rigo5.pdf#page=14), and Theorem 17, p. 17.
