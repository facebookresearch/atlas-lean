# Galbraith–Lin–Scott (GLS) endomorphism over quadratic extension fields

For an elliptic curve $E/\mathbb{F}_p$ and its quadratic twist $E'/\mathbb{F}_{p^2}$ with $p > 3$, the conjugated $p$-power Frobenius map $\psi = \phi \circ \pi_p \circ \phi^{-1}$ is an efficiently computable $\mathbb{F}_{p^2}$-endomorphism of $E'$ satisfying $\psi^2 + 1 = 0$ on $E'(\mathbb{F}_{p^2})[n]$.

Let $p > 3$ be prime, let $E/\mathbb{F}_p$ be an elliptic curve with $p$-power Frobenius endomorphism $\pi_p$, and let $E'/\mathbb{F}_{p^2}$ be a nontrivial quadratic twist of $E$ over $\mathbb{F}_{p^2}$ equipped with an isomorphism $\phi : E \xrightarrow{\sim} E'$ defined over $\mathbb{F}_{p^4}$.

Define the **GLS endomorphism** $\psi \in \operatorname{End}_{\mathbb{F}_{p^2}}(E')$ by

$$
\psi = \phi \circ \pi_p \circ \phi^{-1}.
$$

Then:

1. $\psi$ is defined over $\mathbb{F}_{p^2}$ and can be evaluated on $E'(\mathbb{F}_{p^2})$ in one $p$-power Frobenius application and a few $\mathbb{F}_{p^2}$-multiplications.
2. On the $\mathbb{F}_{p^2}$-rational subgroup $E'(\mathbb{F}_{p^2})$ (or more specifically on any prime-order subgroup $G \subseteq E'(\mathbb{F}_{p^2})$ of order $n > 2p + 1$), the endomorphism satisfies $\psi^2(P) + P = O$ (so $\psi$ acts as a square root of $-1$ modulo $n$).
3. Combining GLS with a GLV endomorphism on $E/\mathbb{F}_p$ (or extending to genus-$2$ Jacobians over $\mathbb{F}_{p^2}$) yields $4$- and $8$-dimensional GLV/GLS scalar decompositions reducing scalar lengths to $O(n^{1/4})$ and $O(n^{1/8})$.

## Depends on

- [Gallant–Lambert–Vanstone (GLV) scalar decomposition](glv-endomorphism-scalar-decomposition.md)

## Proof depends on

- [Gallant–Lambert–Vanstone (GLV) scalar decomposition](glv-endomorphism-scalar-decomposition.md)

## Expansion

Break down into: (1) explicit twisting isomorphism $\phi(x, y) = (u^2 x, u^3 y)$ with $u \in \mathbb{F}_{p^4} \setminus \mathbb{F}_{p^2}$ and $u^2 \in \mathbb{F}_{p^2}$; (2) verification that $\psi = \phi \circ \pi_p \circ \phi^{-1}$ commutes with $\pi_{p^2}$ and hence is $\mathbb{F}_{p^2}$-rational; (3) verification that $\psi^2 = -\pi_{p^2}$ on $E'$, whence $\psi^2 + 1 = 0$ on $E'(\mathbb{F}_{p^2})$; (4) extension to $8$-dimensional decompositions on $\mathbb{Q}$-curves and genus-$2$ Kummer/Jacobian arithmetic.

## Sources

- S. D. Galbraith, X. Lin, and M. Scott, "Endomorphisms for faster elliptic curve cryptography on a large class of curves", *Journal of Cryptology* **24** (2011), 446–469, [doi:10.1007/s00145-010-9065-y](https://doi.org/10.1007/s00145-010-9065-y), Theorem 2.
- J. W. Bos, C. Costello, H. Hisil, and K. Lauter, "High-performance scalar multiplication using 8-dimensional GLV/GLS decomposition", in *CHES 2013*, Lecture Notes in Computer Science 8086, Springer, 2013, pp. 331–348, [doi:10.1007/978-3-642-40349-1_19](https://doi.org/10.1007/978-3-642-40349-1_19).
