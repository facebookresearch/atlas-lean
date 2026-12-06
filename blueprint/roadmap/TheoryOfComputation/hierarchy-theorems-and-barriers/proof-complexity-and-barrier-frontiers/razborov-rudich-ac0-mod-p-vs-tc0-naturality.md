# Naturality of $\mathrm{AC}^0[p]$ lower bounds and the $\mathrm{TC}^0$ cryptographic frontier

For every prime $p$, the Razborov–Smolensky $\mathrm{AC}^0[p]$ lower bound yields a $\mathrm{P}$-natural property (ruling out subexponentially secure PRFs in $\mathrm{AC}^0[p]$), whereas $2^{n^\varepsilon}$-hard DDH puts candidate PRFs in $\mathrm{TC}^0$, obstructing natural proofs.

## Statement

1. *Naturality of $\mathrm{AC}^0[p]$ lower bounds*: For every prime $p$, the Razborov–Smolensky low-degree polynomial-approximation method produces a $\mathrm{P}$-natural combinatorial property with largeness $1 - o(1)$ (hence at least $1/2$ for all sufficiently large $n$) that is useful against $\mathrm{AC}^0[p]$: namely, high $\mathbb{F}_p$-rank of the linear map $T_f : P_{\le k} \to \mathbb{F}_p^{\{0,1\}^n} / P_{\le n - k - 1}$ sending $g \mapsto g \cdot f \bmod P_{\le n - k - 1}$ for $k = \lfloor (n - d - 1)/2 \rfloor$ with $d = \lceil n^{1/3} \rceil$ (where $P_{\le r}$ is the space of multilinear polynomials of degree at most $r$ over $\mathbb{F}_p$). Consequently, by the Razborov–Rudich natural proofs barrier, no subexponentially secure ($2^{n^\varepsilon}$-hard) pseudorandom function family exists in $\mathrm{AC}^0[p]$.

2. *$\mathrm{TC}^0$ barrier frontier*: Assuming the decisional Diffie–Hellman problem is $2^{n^\varepsilon}$-hard against polynomial-size circuits for some constant $\varepsilon > 0$, the Naor–Reingold pseudorandom function family is computable in $\mathrm{TC}^0$ and subexponentially secure, so no $\mathrm{P}/\mathrm{poly}$-natural property is useful against $\mathrm{TC}^0$.

## Proof

For part 1, given the truth table of $f : \{0,1\}^n \to \mathbb{F}_p$ (of length $N = 2^n$), forming the matrix of $T_f$ and computing its $\mathbb{F}_p$-rank takes time $\mathrm{poly}(N)$ (constructivity). If $q \in P_{\le d}$ agrees with $f$ outside a set $E \subseteq \{0,1\}^n$, then for every $g \in P_{\le k}$ we have $\deg(g \cdot q) \le k + d \le n - k - 1$, so $T_q = 0$ (in particular $T_1 = 0$) and $\operatorname{rank}(T_f) = \operatorname{rank}(T_{f - q}) \le |E|$. By the Razborov–Smolensky approximation theorem, every $\mathrm{AC}^0[p]$ circuit has such an approximating polynomial with $|E| = o(\dim P_{\le k})$, proving usefulness. Conversely, a uniformly random $f$ achieves $\operatorname{rank}(T_f) \ge \frac{1}{2} \dim P_{\le k}$ with probability $1 - o(1)$ (largeness). Part 2 follows directly from Razborov–Rudich applied to the $\mathrm{TC}^0$-computable Naor–Reingold pseudorandom function family under $2^{n^\varepsilon}$-hard DDH.

## Depends on

- [Razborov-Rudich: the natural proofs barrier](../natural-proofs-barrier/razborov-rudich-natural-proofs.md)
- [Natural property](../natural-proofs-barrier/natural-property.md)
- [Smolensky's theorem: MOD_q is not in AC0[p]](../../circuit-complexity/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)
- [The Naor–Reingold function is a PRF under DDH](../../../ComputerScience/cryptography/symmetric-key/pseudorandom-function-constructions/naor-reingold-prf-security-under-ddh.md)

## Proof depends on

- [Razborov-Rudich: the natural proofs barrier](../natural-proofs-barrier/razborov-rudich-natural-proofs.md)
- [Natural property](../natural-proofs-barrier/natural-property.md)
- [Smolensky's theorem: MOD_q is not in AC0[p]](../../circuit-complexity/constant-depth-circuit-lower-bounds/smolensky-s-theorem-mod-q-is-not-in-ac0-p.md)
- [Razborov–Smolensky polynomial approximation of AC0[p]](../../circuit-complexity/constant-depth-circuit-lower-bounds/razborovsmolensky-polynomial-approximation-of.md)
- [The Naor–Reingold function is a PRF under DDH](../../../ComputerScience/cryptography/symmetric-key/pseudorandom-function-constructions/naor-reingold-prf-security-under-ddh.md)

## Sources

- A. A. Razborov and S. Rudich, "Natural proofs", *Journal of Computer and System Sciences* 55(1):24–35, 1997, Sections 3–4, [https://doi.org/10.1006/jcss.1997.1494](https://doi.org/10.1006/jcss.1997.1494).
- M. Naor and O. Reingold, "Number-theoretic constructions of efficient pseudo-random functions", *Journal of the ACM* 51(2):231–262, 2004, [https://doi.org/10.1145/972639.972643](https://doi.org/10.1145/972639.972643).
