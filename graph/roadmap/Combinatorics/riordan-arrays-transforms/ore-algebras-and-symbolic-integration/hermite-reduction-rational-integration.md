# Hermite reduction for rational function integration

Over a field $K$ of characteristic $0$, Hermite reduction decomposes any rational function $f = A/D \in K(x)$ into $f = g' + h$ with $g, h \in K(x)$ such that $h$ has a squarefree denominator, using only polynomial GCDs and Bézout identities without factoring $D$.

Let $K$ be a field of characteristic $0$, equip $K(x)$ with the standard derivation $D_x(x) = 1$ ($D_x|_K = 0$), and let $f = A / D \in K(x)$ with $A, D \in K[x]$, $D$ monic, and $\gcd(A, D) = 1$. Write the squarefree factorization of $D$ as

$$
D = \prod_{j=1}^{m} D_j^j
$$

with pairwise coprime monic squarefree polynomials $D_1, \dots, D_m \in K[x]$.

**Hermite Reduction Theorem (Hermite 1872; Bronstein 2005):** There exist effectively computable rational functions $g, h \in K(x)$ such that

$$
f = g' + h
$$

where the denominator of $h$ (in lowest terms) is squarefree and divides $\prod_{j=1}^{m} D_j$. Specifically, maintain the current remainder $A_{\mathrm{cur}} / D_{\mathrm{cur}}$ (initially $A / D$) and iterate over each factor $V$ of highest multiplicity $k \ge 2$ in $D_{\mathrm{cur}}$, writing $D_{\mathrm{cur}} = U V^k$ with $\gcd(U, V) = 1$. Because $V$ is squarefree and $\operatorname{char} K = 0$, $\gcd(V, U V') = 1$; solving the extended Euclidean Bézout identity $B U V' + C V = A_{\mathrm{cur}}$ with $\deg B < \deg V$ yields the integration-by-parts reduction step

$$
\frac{A_{\mathrm{cur}}}{U V^k} = \left(-\frac{B}{(k - 1)\, V^{k - 1}}\right)' + \frac{C + \bigl(B' / (k - 1)\bigr)\, U}{U V^{k - 1}},
$$

which adds $-B / ((k - 1) V^{k - 1})$ to $g$ and replaces $A_{\mathrm{cur}} / D_{\mathrm{cur}}$ by the reduced fraction whose denominator has strictly smaller multiplicity at $V$, terminating once every remaining denominator factor is simple. Writing $h = P + A_0 / D_0$ ($P, A_0, D_0 \in K[x]$, $D_0$ squarefree, $\deg A_0 < \deg D_0$), $f$ has a rational antiderivative in $K(x)$ if and only if $A_0 = 0$.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)

## Sources

- C. Hermite, "Sur l'intégration des fractions rationnelles," *Ann. Sci. Éc. Norm. Supér.* (2) 1 (1872), 215–218, <https://doi.org/10.24033/asens.79>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 2 (§2.2–§2.3, Theorem 2.2.1), <https://doi.org/10.1007/b138171>.
