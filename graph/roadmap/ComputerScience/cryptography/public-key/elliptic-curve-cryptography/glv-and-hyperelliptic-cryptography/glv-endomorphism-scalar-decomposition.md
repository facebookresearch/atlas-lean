# Gallant–Lambert–Vanstone (GLV) scalar decomposition

On an elliptic curve $E/\mathbb{F}_q$ with an efficiently computable endomorphism $\psi$ acting as multiplication by $\lambda \pmod{n}$ on a prime-order subgroup of order $n$, any scalar $k \in [0, n-1]$ decomposes as $k \equiv k_1 + k_2 \lambda \pmod{n}$ with $\max(|k_1|, |k_2|) \le C\sqrt{n}$.

Let $E/\mathbb{F}_q$ be an elliptic curve with a subgroup $G = \langle P \rangle \subseteq E(\mathbb{F}_q)$ of prime order $n$, and let $\psi \in \operatorname{End}(E)$ be an endomorphism satisfying a quadratic characteristic polynomial $X^2 + rX + s = 0$ with small integer coefficients ($|r|, |s| = O(1)$) and $\psi(P) = [\lambda]P$ for an integer $\lambda \not\equiv 0 \pmod{n}$.

Define the two-dimensional lattice $L = \{(v_1, v_2) \in \mathbb{Z}^2 : v_1 + v_2 \lambda \equiv 0 \pmod{n}\}$ of determinant $n$, and let $v^{(1)}, v^{(2)} \in L$ be a Lagrange/Gauss-reduced basis of $L$. By Minkowski's theorem, $\|v^{(1)}\|_2 \le \sqrt{2/\sqrt{3}}\,\sqrt{n}$ and $\|v^{(2)}\|_2 = O(\sqrt{n})$ (more precisely, $\max(\|v^{(1)}\|_2, \|v^{(2)}\|_2) \le (1 + |r| + |s|)\sqrt{n}$ when the discriminant of $\psi$ is bounded).

For any scalar $k \in \mathbb{Z}$, rounding $(k, 0)$ to the nearest lattice point $u = c_1 v^{(1)} + c_2 v^{(2)} \in L$ via Babai's nearest-plane algorithm produces integers $(k_1, k_2) = (k, 0) - u$ such that

$$
k \equiv k_1 + k_2 \lambda \pmod{n}, \qquad [k]P = [k_1]P + [k_2]\psi(P),
$$

with $|k_1|, |k_2| \le \frac{1}{2}(\|v^{(1)}\|_2 + \|v^{(2)}\|_2) = O(\sqrt{n})$, halving the number of point doublings required by Shamir's trick.

## Depends on

- [Elliptic-curve discrete logarithm problem](../elliptic-curve-discrete-logarithm-problem.md)
- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)

## Proof depends on

- [The Lenstra–Lenstra–Lovász algorithm](../../../../algebraic-and-numerical-algorithms/lattice-basis-reduction/the-lenstralenstralovasz-algorithm.md)

## Expansion

Use the lattice $L = \ker((v_1, v_2) \mapsto v_1 + v_2 \lambda \bmod n)$ of index $n$ in $\mathbb{Z}^2$; verify that two linearly independent short vectors come from the extended Euclidean algorithm on $(n, \lambda)$ stopping at the first remainder $< \sqrt{n}$, and bound $|k_1|, |k_2|$ via the triangle inequality after rounding $(k, 0)$ in the basis $(v^{(1)}, v^{(2)})$.

## Sources

- R. P. Gallant, R. J. Lambert, and S. A. Vanstone, "Faster point multiplication on elliptic curves with efficient endomorphisms", in *CRYPTO 2001*, Lecture Notes in Computer Science 2139, Springer, 2001, pp. 190–200, [doi:10.1007/3-540-44647-8_11](https://doi.org/10.1007/3-540-44647-8_11), Section 4.
