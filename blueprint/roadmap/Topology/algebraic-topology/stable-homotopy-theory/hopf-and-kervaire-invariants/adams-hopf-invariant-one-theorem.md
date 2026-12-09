# Adams Hopf invariant one theorem

Maps $f \colon S^{2n-1} \to S^n$ of mod-$2$ Hopf invariant one ($\operatorname{Sq}^n \neq 0$ on $H^*(C_f; \mathbb{F}_2)$, or odd integral $H(f)$ for $n \ge 2$) exist if and only if $n \in \{1, 2, 4, 8\}$. Equivalently, $h_j \in \operatorname{Ext}_{\mathcal{A}_2}^{1, 2^j}(\mathbb{F}_2, \mathbb{F}_2)$ is a permanent cycle iff $j \in \{0, 1, 2, 3\}$.

For every integer $n \ge 1$, the following conditions are equivalent, and each holds if and only if $n \in \{1, 2, 4, 8\}$:

1. There exists a map $f \colon S^{2n-1} \to S^n$ whose mapping cone $C_f = S^n \cup_f e^{2n}$ has nontrivial Steenrod operation $\operatorname{Sq}^n \colon H^n(C_f; \mathbb{F}_2) \to H^{2n}(C_f; \mathbb{F}_2)$ (for $n \ge 2$, equivalently $H(f)$ is odd; for $n = 1$, $\deg(f) \equiv 0 \pmod 2$ with $v_2(\deg f) = 1$).
2. $n = 2^j$ and the class $h_j = [\xi_1^{2^j}] \in \operatorname{Ext}_{\mathcal{A}_2}^{1, 2^j}(\mathbb{F}_2, \mathbb{F}_2)$ is a permanent cycle in the mod-$2$ Adams spectral sequence for the sphere spectrum (for every $j \ge 4$, Adams's differential satisfies $d_2(h_j) = h_0 h_{j-1}^2 \neq 0$).
3. The sphere $S^{n-1}$ admits an H-space structure (and $S^{n-1}$ is parallelizable).

Consequently, $\mathbb{R}^n$ admits a real division algebra structure (not necessarily associative) if and only if $n \in \{1, 2, 4, 8\}$.

## Expansion

Two settled proof routes can be developed independently: (A) the Adams–Atiyah $K$-theory proof (1966) using Adams operations $\psi^2, \psi^3$ on $\widetilde{K}(C_f) \cong \mathbb{Z}\{u, v\}$ ($n = 2k$), where $\psi^2(u) = 2^k u + \lambda v$ with $\lambda$ odd ($\equiv H(f) \pmod 2$) and $\psi^3(u) = 3^k u + \mu v$, so commutativity $\psi^2 \psi^3 = \psi^3 \psi^2$ yields $2^k (2^k - 1) \mu = 3^k (3^k - 1) \lambda$, forcing $2^k \mid (3^k - 1)$ and hence $k \in \{1, 2, 4\}$ ($n \in \{2, 4, 8\}$); (B) Adams's original secondary cohomology operation proof (1960) decomposing $\operatorname{Sq}^{2^j}$ ($j \ge 4$) in terms of secondary operations $\Phi_{i,k}$ and proving $d_2(h_j) = h_0 h_{j-1}^2$ in the mod-$2$ Adams spectral sequence.

## Depends on

- [Integral Hopf invariant](hopf-invariant.md)
- [Mod-2 Steenrod detection of the Hopf invariant](hopf-invariant-mod-two-steenrod.md)
- [Division-algebra Hopf maps in dimensions 1, 2, 4, and 8](division-algebra-hopf-maps.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)
- [Complex topological $K$-theory in degree zero](../complex-k-theory.md)
- [Adams' theorem on spheres that are H-spaces](../../sphere-calculations/h-space-sphere-iff.md)

## Proof depends on

- [Division-algebra Hopf maps in dimensions 1, 2, 4, and 8](division-algebra-hopf-maps.md)
- [Mod-2 Steenrod detection of the Hopf invariant](hopf-invariant-mod-two-steenrod.md)
- [Complex topological $K$-theory in degree zero](../complex-k-theory.md)
- [Complex Bott periodicity](../bott-periodicity.md)
- [Classical mod-p Adams spectral sequence](../steenrod-algebra-and-adams-spectral-sequence/classical-adams-spectral-sequence.md)

## Sources

- J. F. Adams, [“On the non-existence of elements of Hopf invariant one”](https://doi.org/10.2307/1970147), *Annals of Mathematics* **72** (1960), 20–104, Theorem 1.1.1.
- J. F. Adams and M. F. Atiyah, [“$K$-theory and the Hopf invariant”](https://doi.org/10.1093/qmath/17.1.31), *Quarterly Journal of Mathematics* **17** (1966), 31–38, Theorem 1.
- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.B (H-space and Hopf invariant background).
