# Mimura-Tabata-Hosono theorem on multiple transition-layer steady states of Neumann activator-inhibitor problems

Neumann activator–inhibitor problems with a small activator diffusion and an S-shaped nullcline have, for every $N \ge 1$, steady states with exactly $N$ sharp interior transition layers between the outer branches.

Let $\varepsilon > 0$, $D > 0$ and consider $\varepsilon^2 u'' + f(u, v) = 0$, $Dv'' + g(u, v) = 0$ on $(0, 1)$ with $u' = v' = 0$ at $0$ and $1$, where $f, g$ are smooth, $f = 0$ is S-shaped with outer branches $u = h_\pm(v)$ on which $f_u < 0$, and $J(v) = \int_{h_-(v)}^{h_+(v)} f(s, v)\,ds$ has a simple zero $v^*$. Assume the reduced outer problems $Dv'' + g(h_\pm(v), v) = 0$ are nondegenerate in the sense of the source.

**Theorem (Mimura–Tabata–Hosono 1980).** Under the hypotheses above, for each $N \ge 1$ there is $\varepsilon_N > 0$ such that for $0 < \varepsilon < \varepsilon_N$ there is a steady state $(u^\varepsilon, v^\varepsilon)$ and points $0 < x_1 < \dots < x_N < 1$ with $v^\varepsilon(x_k) \to v^*$, such that for every $\delta > 0$

$$
\lim_{\varepsilon \to 0} \ \sup_{\{x : \min_k \lvert x - x_k \rvert \ge \delta\}} \ \min_{\pm} \lvert u^\varepsilon(x) - h_\pm(v^\varepsilon(x)) \rvert = 0 ,
$$

with $u^\varepsilon$ switching between the two branches across each layer of width $O(\varepsilon)$, while $v^\varepsilon$ stays uniformly smooth. The layer positions solve the reduced matching problem.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Reduced outer problems on the two stable branches of the nullcline
2. Inner heteroclinic layer problem and the equal-area condition J(v*) = 0
3. Fixed-point justification of the matched composite expansion

## Sources

- [M. Mimura, M. Tabata and Y. Hosono, *Multiple Solutions of Two-Point Boundary Value Problems of Neumann Type with a Small Parameter*, SIAM J. Math. Anal. 11 (1980), 613-631](https://doi.org/10.1137/0511057)
