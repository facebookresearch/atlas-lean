# Batched multi-point and multi-polynomial KZG openings

Multiple KZG polynomial commitments can be opened at a shared point via random linear combination, and a single polynomial can be opened at a subset $S \subset \mathbb{F}_p$ in one group element using the vanishing polynomial $Z_S(X)$.

Let $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ be a prime-order bilinear group of order $p$ with KZG reference string of degree bound $t \ge 1$ containing powers up to $[\alpha^t]_1$ and $[\alpha^s]_2$ for multi-point batch size $s \le t$.

1. (*Multi-point opening*) For a polynomial $f \in \mathbb{F}_p[X]$ of degree at most $t$ and a nonempty set $S = \{z_1, \dots, z_s\} \subset \mathbb{F}_p$ of $s \le t$ distinct points, let $r_S(X)$ be the unique polynomial of degree less than $s$ interpolating $(z_i, f(z_i))$ and $Z_S(X) = \prod_{z \in S}(X - z)$. Then $w_S = [(f(\alpha) - r_S(\alpha)) / Z_S(\alpha)]_1$ satisfies the single pairing check

$$
e\bigl(C - [r_S(\alpha)]_1,\, [1]_2\bigr) = e\bigl(w_S,\, [Z_S(\alpha)]_2\bigr),
$$

and in the AGM any algebraic adversary passing this check with $f|_S \ne r_S|_S$ solves the $(t, s)$-DLOG problem (given powers up to $[\alpha^t]_1$ and $[\alpha^s]_2$).
2. (*Multi-polynomial batching at one point*) Given $k \ge 1$ commitments $C_1, \dots, C_k$ to polynomials $f_1, \dots, f_k$ of degree at most $t$, a point $z \in \mathbb{F}_p$, claimed values $y_1, \dots, y_k$, and a uniform verifier challenge $\gamma \leftarrow \mathbb{F}_p$, opening the combined commitment $C_\gamma = \sum_{j=1}^k \gamma^{j-1} C_j$ to $y_\gamma = \sum_{j=1}^k \gamma^{j-1} y_j$ at $z$ is extractable against algebraic adversaries in the AGM under the SDH assumption (Marlin, Theorem B.12).

## Expansion

For (1), polynomial division by $Z_S(X)$ gives $f(X) - r_S(X) = Q(X) Z_S(X)$ if and only if $f(z) = r_S(z)$ for every $z \in S$. In the AGM, the pairing equation implies $P(X) = f(X) - r_S(X) - Q(X) Z_S(X)$ vanishes at $\alpha$; if $f(z_i) \ne r_S(z_i)$ for some $z_i \in S$, then $P(z_i) \ne 0$, so $P$ is nonzero and factoring $P$ recovers $\alpha$. For (2), if $f_j(z) \ne y_j$ for some $j$, then the degree-$(k-1)$ polynomial $\sum_{j=1}^k \Gamma^{j-1} (f_j(z) - y_j)$ is nonzero and vanishes at a uniform $\gamma \in \mathbb{F}_p$ with probability at most $(k - 1)/p$; otherwise single-polynomial AGM extractability applies to $C_\gamma$. Derived here, not stated in the cited sources: this argument bounds the error of (2) by $(k - 1)/p + \mathrm{Adv}^{t\text{-}\mathrm{DLOG}}(\mathcal{B})$.

## Depends on

- [Knowledge soundness of KZG polynomial commitments in the AGM](kzg-knowledge-soundness-agm.md)
- [Security of KZG polynomial commitments](../../security-of-kzg-polynomial-commitments.md)

## Proof depends on

- [Knowledge soundness of KZG polynomial commitments in the AGM](kzg-knowledge-soundness-agm.md)
- [Security of KZG polynomial commitments](../../security-of-kzg-polynomial-commitments.md)

## Sources

- A. Kate, G. M. Zaverucha, and I. Goldberg, "Constant-Size Commitments to Polynomials and Their Applications", *ASIACRYPT 2010*, LNCS 6477, Section 3.3 ([DOI 10.1007/978-3-642-17373-8_11](https://doi.org/10.1007/978-3-642-17373-8_11)).
- A. Chiesa, Y. Hu, M. Maller, P. Mishra, N. Vesely, and N. Ward, "Marlin: Preprocessing zkSNARKs with Universal and Updatable SRS", *EUROCRYPT 2020*, LNCS 12105, Section 4 ([DOI 10.1007/978-3-030-45721-1_26](https://doi.org/10.1007/978-3-030-45721-1_26)).
