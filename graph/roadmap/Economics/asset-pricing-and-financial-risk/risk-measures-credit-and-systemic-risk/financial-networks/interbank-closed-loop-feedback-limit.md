# Pointwise limit of the finite-bank closed-loop lending feedback

Let $T>0$, $a\ge 0$, $q>0$, $\epsilon\ge q^2$, and $c>0$. For each integer $N\ge 2$, let $\eta^{(N)}$ be the closed-loop interbank Riccati solution on $[0,T]$:

$$
\dot\eta^{(N)}_t=2(a+q)\eta^{(N)}_t+(1-N^{-2})(\eta^{(N)}_t)^2-(\epsilon-q^2),\qquad \eta^{(N)}_T=c.
$$

Let $\eta$ solve the same terminal-value equation with the quadratic coefficient replaced by $1$. For every $t\in[0,T]$, $\eta^{(N)}_t\to\eta_t$ as $N\to\infty$. In particular, at any fixed real inputs $r$ and $x$ representing the average reserve and an individual reserve, respectively, the finite-bank equilibrium feedback converges as follows:

$$
\bigl(q+(1-N^{-1})\eta^{(N)}_t\bigr)(r-x)\longrightarrow(q+\eta_t)(r-x).
$$

## Depends on

- [Mean-field game of interbank lending and systemic risk](mean-field-game-of-interbank-lending-and-systemic-risk.md)
- [Riccati equations of the interbank lending game have explicit solutions](riccati-equations-of-the-interbank-lending-game-have-unique-solutions.md)

## Proof depends on

None.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, Communications in Mathematical Sciences 13(4) (2015), 911–933, doi:10.4310/CMS.2015.v13.n4.a4, Section 3.2, equations (3.22)–(3.25), p. 922; Section 3.4, closed-loop feedback formula, p. 924; Section 5.1, equation (5.8) and the limiting formulas that follow it, p. 930.
