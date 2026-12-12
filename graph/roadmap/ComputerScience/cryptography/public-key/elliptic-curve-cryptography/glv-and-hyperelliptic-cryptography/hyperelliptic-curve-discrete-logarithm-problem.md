# Hyperelliptic curve discrete logarithm problem (HECDLP)

Given a hyperelliptic curve $C/\mathbb{F}_q$ of genus $g \ge 2$ and two divisor classes $D_1, D_2 \in \mathrm{Jac}(C)(\mathbb{F}_q)$ with $D_2 \in \langle D_1 \rangle$, the hyperelliptic curve discrete logarithm problem (HECDLP) asks for an integer $k$ such that $D_2 = [k]D_1$.

Let $\mathbb{F}_q$ be a finite field and let $C/\mathbb{F}_q$ be a smooth, projective, geometrically irreducible hyperelliptic curve of genus $g \ge 2$ with Jacobian group $\mathrm{Jac}(C)(\mathbb{F}_q)$ of cardinality satisfying the Hasse–Weil bounds

$$
(\sqrt{q} - 1)^{2g} \le \#\mathrm{Jac}(C)(\mathbb{F}_q) \le (\sqrt{q} + 1)^{2g}.
$$

An instance of the **hyperelliptic curve discrete logarithm problem (HECDLP)** is a triple $(C, D_1, D_2)$ where $D_1, D_2 \in \mathrm{Jac}(C)(\mathbb{F}_q)$ (typically represented in Mumford coordinates) and $D_2 \in \langle D_1 \rangle$. A solution is an integer $k \in \{0, 1, \dots, \operatorname{ord}(D_1) - 1\}$ satisfying

$$
D_2 = [k]D_1 \quad \text{in } \mathrm{Jac}(C)(\mathbb{F}_q).
$$

For genus $g = 2$, the group order has size $\approx q^2$, so a $128$-bit prime field gives a $\approx 256$-bit cryptographic group with no known classical attack faster than generic $O(q)$ square-root algorithms for curves without small embedding degree or special splitting.

## Depends on

- [Elliptic-curve discrete logarithm problem](../elliptic-curve-discrete-logarithm-problem.md)
- [Jacobian of a smooth proper curve](../../../../../AlgebraicGeometry/algebraic-curves/jacobians-of-curves/jacobian.md)

## Proof depends on

None.

## Sources

- N. Koblitz, "Hyperelliptic cryptosystems", *Journal of Cryptology* **1** (1989), 139–150, [doi:10.1007/BF02252872](https://doi.org/10.1007/BF02252872).
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, [doi:10.1017/CBO9781139012843](https://doi.org/10.1017/CBO9781139012843), Chapter 10 and Chapter 15.
