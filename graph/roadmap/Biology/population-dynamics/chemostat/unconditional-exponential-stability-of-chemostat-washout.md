# Unconditional exponential stability of chemostat washout

For the chemostat with $D, y, \mu_m, K_s > 0$, feed substrate $S_f > 0$ and $D > D_c = \mu(S_f)$, there are
$\delta, C, \alpha > 0$ with the following property. For each initial value $(X_0, S_0)$ in the closed quadrant
$X \ge 0$, $S \ge 0$ at distance less than $\delta$ from the washout state $(0, S_f)$, in the maximum norm, there is a
solution on $[0, \infty)$ with $(X(0), S(0)) = (X_0, S_0)$, and every solution on $[0, \infty)$ with this initial value
satisfies

$$\bigl\lVert (X(t), S(t)) - (0, S_f) \bigr\rVert \le C e^{-\alpha t}\,\bigl\lVert (X_0, S_0) - (0, S_f) \bigr\rVert
\qquad (t \ge 0).$$

## Proof depends on

- [Chemostat equilibria and the washout threshold](chemostat-equilibria-and-washout.md), for the washout state and $D_c$

## Proof sketch

- Exponential attraction to chemostat washout above the critical dilution rate, for the decay estimate
- Forward invariance and global existence for the chemostat, for existence on $[0, \infty)$

## Sources

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing; freely distributed by the authors at <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/> (page numbers below are the printed ones): Section 10.5, Equations 10.18–10.19 and the washout steady state (pp. 596–597).
