# Rosenhain normal form for genus-two curves

Over a field $k$ of characteristic different from $2$, every genus-$2$ curve with $k$-rational Weierstrass points is isomorphic to a Rosenhain curve $y^2 = x(x-1)(x-\lambda_1)(x-\lambda_2)(x-\lambda_3)$ with distinct $\lambda_i \in k \setminus \{0, 1\}$.

Let $k$ be a field with $\operatorname{char}(k) \neq 2$. Every smooth projective curve $C/k$ of genus $2$ is hyperelliptic and has $6$ Weierstrass points over $\bar{k}$. When all six Weierstrass points are $k$-rational (equivalently, $\mathrm{Jac}(C)[2] \subseteq \mathrm{Jac}(C)(k)$), a unique projective linear transformation $\mathrm{PGL}_2(k)$ sends three ordered Weierstrass points to $0, 1, \infty$, placing $C$ into **Rosenhain normal form**:

$$
y^2 = x(x - 1)(x - \lambda_1)(x - \lambda_2)(x - \lambda_3),
$$

where the **Rosenhain invariants** $(\lambda_1, \lambda_2, \lambda_3) \in k^3$ satisfy $\lambda_i \notin \{0, 1\}$ and $\lambda_i \neq \lambda_j$ for $i \neq j$.

Over $\mathbb{C}$, the Rosenhain invariants of a principally polarized abelian surface $\mathbb{C}^2 / (\mathbb{Z}^2 + \tau \mathbb{Z}^2)$ with period matrix $\tau \in \mathcal{H}_2$ are expressed explicitly as ratios of fourth powers of even Siegel theta constants $\vartheta[\delta](0, \tau)$ (Thomae's formula), providing a direct bridge from level-$2$ Siegel modular forms to explicit genus-$2$ curve equations.

## Depends on

- [Hyperelliptic curve and affine Weierstrass model](hyperelliptic-curve-and-weierstrass-model.md)

## Proof depends on

None.

## Sources

- D. Mumford, *Tata Lectures on Theta II*, Progress in Mathematics 43, Birkhäuser, 1984, [doi:10.1007/978-0-8176-4578-6](https://doi.org/10.1007/978-0-8176-4578-6), Chapter IIIa, Section 8 (Thomae's formula).
- A. Enge and E. Thomé, "Computing class polynomials for abelian surfaces", *Experimental Mathematics* **23** (2014), 129–145, [doi:10.1080/10586458.2014.880814](https://doi.org/10.1080/10586458.2014.880814).
