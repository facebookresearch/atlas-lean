# Rothstein–Trager and Lazard–Rioboo–Trager logarithmic integration theorem

For a proper rational function $A/D \in K(x)$ with monic squarefree denominator $D$, the residues of $A/D$ are precisely the roots of the resultant $\operatorname{Res}_x(D(x), A(x) - t D'(x))$, yielding the logarithmic integral over the minimal splitting field.

Let $K$ be a field of characteristic $0$ with algebraic closure $\overline{K}$, and let $A, D \in K[x]$ satisfy $D$ monic and squarefree, $\gcd(A, D) = 1$, and $\deg A < \deg D$ (the proper squarefree remainder output by Hermite reduction). Define the **Rothstein–Trager resultant**

$$
R(t) = \operatorname{Res}_x\bigl(D(x),\, A(x) - t\, D'(x)\bigr) \in K[t].
$$

**Rothstein–Trager Theorem (1976; Lazard–Rioboo 1990):**

1. **Exact logarithmic formula:** Let $c_1, \dots, c_s \in \overline{K}$ be the distinct roots of $R(t)$ in $\overline{K}$, and for each $i$ set $v_i(x) = \gcd(D(x),\, A(x) - c_i D'(x)) \in K(c_i)[x]$ (monic). Then $D(x) = \prod_{i=1}^{s} v_i(x)$ is a pairwise coprime factorization over $\overline{K}[x]$ and

$$
\frac{A(x)}{D(x)} = \sum_{i=1}^{s} c_i\, \frac{v_i'(x)}{v_i(x)}, \qquad \text{so} \qquad \int \frac{A(x)}{D(x)}\, dx = \sum_{i=1}^{s} c_i\, \log v_i(x).
$$

2. **Minimal constant field and subresultant form:** The field $K(c_1, \dots, c_s)$ is the smallest algebraic extension of $K$ over which $\int (A/D)\,dx$ can be written as a sum of logarithms of polynomials. Moreover (Lazard–Rioboo–Trager), writing the primitive squarefree factorization $R(t) = \prod_{k=1}^{m} Q_k(t)^k$ in $K[t]$, for any root $c$ of $Q_k$: if $k = \deg D$ then $v_i = D$ directly; if $1 \le k < \deg D$ then evaluating the $k$-th subresultant polynomial of $D(x)$ and $A(x) - t D'(x)$ at $t = c$ recovers $v_i(x)$ up to a nonzero constant factor (so dividing by its leading coefficient gives monic $v_i$) without computing GCDs over algebraic number fields.

## Depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Hermite reduction for rational function integration](hermite-reduction-rational-integration.md)

## Proof depends on

- [Differential field and elementary differential extension](differential-field-and-elementary-extension.md)
- [Hermite reduction for rational function integration](hermite-reduction-rational-integration.md)

## Sources

- B. M. Trager, "Algebraic factoring and rational function integration," in *Proc. SYMSAC '76*, ACM (1976), 219–226, <https://doi.org/10.1145/800205.806338>.
- D. Lazard and R. Rioboo, "Integration of rational functions: rational computation of the logarithmic part," *J. Symbolic Comput.* 9 (1990), 113–115, <https://doi.org/10.1016/S0747-7171(08)80027-2>.
- M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed., Springer (2005), Chapter 2 (Theorem 2.4.1 and §2.5), <https://doi.org/10.1007/b138171>.
