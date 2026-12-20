# Burnside–Frobenius character formula for simple and double Hurwitz numbers

By Schur's lemma and character orthogonality on the center $Z(\mathbb{C}[S_d])$, disconnected simple and double Hurwitz numbers are given explicitly as finite sums over partitions $\lambda \vdash d$ weighted by $f_2(\lambda)^r$ and symmetric-group character values $\chi^\lambda$.

Let $d \ge 1$, $r \ge 0$, and let $\mu, \nu \vdash d$ with centralizer sizes $z_\mu, z_\nu$. Expanding $C_{(2,1^{d-2})}^r$ in the basis of central orthogonal idempotents $e_\lambda = \frac{\dim V_\lambda}{d!} \sum_{w \in S_d} \chi^\lambda(w) w$ of $Z(\mathbb{C}[S_d])$ and extracting coefficients yields the **Burnside–Frobenius formulas**:

1. **Disconnected simple Hurwitz numbers**:

$$h^\bullet_{r;\mu} = \frac{1}{z_\mu} \sum_{\lambda \vdash d} \frac{\dim V_\lambda}{d!} \, f_2(\lambda)^r \, \chi^\lambda(\mu);$$

2. **Disconnected double Hurwitz numbers**:

$$H^\bullet_r(\mu, \nu) = \frac{1}{z_\mu z_\nu} \sum_{\lambda \vdash d} f_2(\lambda)^r \, \chi^\lambda(\mu) \, \chi^\lambda(\nu);$$

3. **Connected vs. disconnected generating functions**: assembling all $d \ge 0$ and $\mu \vdash d$ into formal power series in power-sum variables $p_\mu = \prod_i p_{\mu_i}$ and branch parameter $u$, the disconnected and connected generating series satisfy $H^\circ(u; \mathbf{p}) = \log H^\bullet(u; \mathbf{p})$.

**Worked checks**: for $d = 3, r = 4, \mu = (1, 1, 1)$ ($z_{(1^3)} = 6$), the partitions $(3), (2,1), (1^3)$ have $\dim V_\lambda = 1, 2, 1$ and $f_2(\lambda) = 3, 0, -3$, giving $h^\bullet_{4;(1^3)} = \frac{1}{6}(\frac{1}{6} \cdot 3^4 + 0 + \frac{1}{6} \cdot (-3)^4) = \frac{9}{2}$ ($27$ tuples, of which $3$ are disconnected and $24$ transitive, so $h_{0;(1^3)} = 4$ and $H_{0;(1^3)}^{\mathrm{lab}} = 24$). For single-cycle genus-$0$ covers ($r = d - 1, \mu = (d)$), the formula evaluates to Hurwitz's 1891 closed count $h_{0;(d)} = d^{d-3}$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Eigenvalue of the transposition class sum on Specht modules via Jucys–Murphy elements](symmetric-group-center-and-jucys-murphy-elements.md)

## Proof depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Eigenvalue of the transposition class sum on Specht modules via Jucys–Murphy elements](symmetric-group-center-and-jucys-murphy-elements.md)
- [Irreducible characters span the class functions](../../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/mem-span-irr-characters-of-is-class-func.md)
- [Scalar product of symmetric polynomials](../../../../../Combinatorics/symmetric-functions-q-analogues/symmetric-functions-and-skew-young-tableaux/symmetric-scalar-product.md)

## Sources

- F. G. Frobenius, *Über Gruppencharaktere*, Sitzungsber. Preuss. Akad. Wiss. Berlin (1896), pp. 985–1021; A. D. Mednykh, *Nonequivalent coverings of Riemann surfaces with a prescribed ramification type*, Sib. Math. J. 25 (1984), pp. 606–625, [https://doi.org/10.1007/bf00968900](https://doi.org/10.1007/bf00968900).
- A. Okounkov, *Toda equations for Hurwitz numbers*, Math. Res. Lett. 7 (2000), §1–§2, pp. 447–453, [https://doi.org/10.4310/MRL.2000.v7.n4.a10](https://doi.org/10.4310/MRL.2000.v7.n4.a10).
- R. Cavalieri and E. Miles, *Riemann Surfaces and Algebraic Curves*, Cambridge University Press, 2016, Chapter 11, Theorem 11.1.3, pp. 180–188, [https://doi.org/10.1017/CBO9781316569252](https://doi.org/10.1017/CBO9781316569252).
