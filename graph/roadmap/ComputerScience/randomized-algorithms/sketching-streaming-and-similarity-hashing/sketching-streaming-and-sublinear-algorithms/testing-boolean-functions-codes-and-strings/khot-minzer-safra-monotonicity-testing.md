# Khot–Minzer–Safra: monotonicity testing via a directed Talagrand inequality

Khot, Minzer and Safra proved a directed analogue of Talagrand's isoperimetric inequality on the hypercube and deduced that monotonicity of Boolean functions on $\{0,1\}^n$ can be tested non-adaptively with one-sided error using $\tilde O(\sqrt{n}/\varepsilon^2)$ queries, which is optimal in $n$ up to polylogarithmic factors for every sufficiently small fixed distance $\varepsilon$.

**Theorem (Khot–Minzer–Safra, 2018).** For $n\ge1$, $0<\varepsilon<1$ and $f : \{0,1\}^n \to \{0,1\}$, let $I^-_f(x)$ be the number of coordinates $i$ such that flipping coordinate $i$ of $x$ produces a violation of monotonicity at the edge $\{x, x \oplus e_i\}$ (the larger point has the smaller value). If $f$ is $\varepsilon$-far from monotone (must be changed on at least $\varepsilon 2^n$ points to become monotone), then

$$
\mathbb{E}_x\Bigl[\sqrt{I^-_f(x)}\Bigr] \ge \tilde\Omega(\varepsilon),
$$

where $\tilde\Omega(\varepsilon)$ denotes a quantity at least $\varepsilon / (C \log^{C}(2n/\varepsilon))$ for an absolute constant $C \ge 1$. Consequently, there is a non-adaptive one-sided tester for monotonicity of Boolean functions on $\{0,1\}^n$ making $O\bigl(\sqrt{n}\,\varepsilon^{-2} \log^{C}(2n/\varepsilon)\bigr)$ queries for an absolute constant $C$, which always accepts monotone functions and rejects $\varepsilon$-far functions with probability at least $2/3$; for every sufficiently small fixed $\varepsilon$ this matches the $\tilde\Omega(\sqrt{n})$ lower bound for non-adaptive one-sided testers up to polylogarithmic factors. (For $\varepsilon > 1/2$ no function is $\varepsilon$-far, since one of the two constant functions differs from $f$ on at most half of the points, and no query is needed.)

## Expansion

Talagrand's inequality bounds below the expected square root of the number of sensitive coordinates by the variance of $f$; the directed version replaces sensitivity by the number of violated edges at each point, and its proof combines a robust Talagrand-type inequality with a reduction from Boolean functions far from monotone to functions with many disjoint violations, through careful combinatorial switching operators. The tester picks a random point, takes a random walk upward of a length chosen from a geometric range, and checks for a violation; the directed isoperimetric inequality bounds below the probability of finding one.

Key unstated prerequisites needed before this node is ready for formalization:

- Monotone Boolean functions, the edge tester and distance to monotonicity.
- Talagrand's isoperimetric inequality and total influence on the hypercube.
- Path testers and their analysis via directed isoperimetry.

## Depends on

None.

## Proof depends on

- [Total influence on the Boolean cube](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/bool-total-influence.md)

## Sources

- S. Khot, D. Minzer and M. Safra, “On Monotonicity Testing and Boolean Isoperimetric-type Theorems”, *SIAM Journal on Computing* 47(6) (2018), 2238–2276, [doi:10.1137/16m1065872](https://doi.org/10.1137/16m1065872) (main theorems).
