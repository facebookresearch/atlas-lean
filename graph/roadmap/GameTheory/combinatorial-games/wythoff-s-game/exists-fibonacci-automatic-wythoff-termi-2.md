# Golden-ratio formula for Wythoff's game with terminal positions up to total 4

Let
$\varphi$ be the golden ratio. Let $a_n$ be the least natural number greater than $4$ that
differs from $a_i$ and $b_i$ for all $i < n$, and let $b_n = a_n + n + 5$. Then there is a
Fibonacci-automatic sequence $g_4 : \mathbb{N} \to \mathbb{N}$ with $g_4(n) \le 2$ for all $n$
such that, for every $n \ge 0$, $a_n = \lfloor (n + 2)\varphi \rfloor + g_4(n + 1)$ and
$b_n = \lfloor (n + 2)\varphi^2 \rfloor + g_4(n + 1) + 3$.

The pairs $(a_n,b_n)$ enumerate the non-terminal P-positions with $a_n<b_n$ in the variant $K^4$ of Wythoff's game, where a position $(x,y)$ is terminal if $x+y\le 4$.

The statement asks for the existence of $g_4$. Renard and Rigo give a specific sequence in §3.3. They iterate the morphism $\mu_4$ starting at $0$. Since $\mu_4(0)=01$, each iterate is a prefix of the next. Applying their coding $\rho_4$ to the resulting infinite word gives the sequence $\rho_4(\mu_4^\omega(0))$.

## Sources

- Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, [§3.3, equation (4) and Theorem 14, pp. 14–15](https://cs.uwaterloo.ca/journals/JIS/VOL29/Rigo/rigo5.pdf#page=14), and Theorem 17, p. 17.
