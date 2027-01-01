# Twisted Mahler residues characterize rational summability

Let $K$ be algebraically closed of characteristic zero. Fix an integer $p\ge2$ and a twist $\lambda\in\mathbb Z$, and write $w=p^\lambda\in K^\times$. For $f\in K(x)$ the following are equivalent:

1. There is a $g\in K(x)$ such that $f(x)=w\,g(x^p)-g(x)$.
2. The vector $\operatorname{dres}_\lambda(f,\infty)$ is zero, and $\operatorname{dres}_\lambda(f,\tau,k)$ is the zero vector for every Mahler tree $\tau$ and every integer $k\ge1$.

Here $p$ need not be prime. The residues are defined from partial fractions as follows (Arreche–Zhang, Definitions 5.1, 5.7 and 5.12).

### The Laurent part and its residue at infinity

Write $f=f_\infty+\sum_{\alpha\in K^\times}\sum_{s\ge1} c_s(\alpha)/(x-\alpha)^s$, where $f_\infty=\sum_{i\in\mathbb Z} a_i x^i$ is Laurent and both sums have finite support. In particular the pole at zero belongs to the Laurent part. Partition the exponents into $\{0\}$ and the trajectories $\theta=\{ip^j:j\ge0\}$ for $p\nmid i$. On a trajectory with some nonzero coefficient, put $h=\max\{j:a_{ip^j}\ne0\}$. The $\theta$-coordinate of the residue at infinity is

$$
  w^h\sum_{j=0}^h w^{-j}a_{ip^j}.
$$

It is zero on an absent trajectory. Its $\{0\}$-coordinate is $a_0$ if $\lambda=0$, and zero otherwise.

### Trees and transport of pole coefficients

Write $P(\alpha)=\alpha^p$, with $P^j$ denoting iteration. A **Mahler tree** is an equivalence class of nonzero elements under $\alpha\sim\beta$ if $P^r(\alpha)=P^s(\beta)$ for some $r,s\ge0$. Let $m$ be the highest pole order in the tree, or zero if it contains no pole of $f$. The tree residue of order $k$ has coordinates indexed by $\alpha\in\tau$; it is zero for $k>m$.

For the formulas below use normalized coefficients $C_s(\alpha)=\alpha^{-s}c_s(\alpha)$, taking missing coefficients to be zero. For $1\le k\le s$ and $j\ge0$ set

$$
 v^s_{k,j}=[z^{s-k}]\left(\frac{(1+z)^{p^j}-1}{z}\right)^{-s},\qquad
 (T_j U)_k(\alpha)=w^j\sum_{s\ge k}v^s_{k,j}\,U_s(P^j\alpha).
$$

The bracket takes a coefficient of the power series at zero. These are the universal coefficients of (2.5); $T_j$ transports normalized principal parts under $w^j f(x^{p^j})$, and $T_0$ is the identity. All arrays in these formulas vanish in sufficiently high order. A normalized residue coordinate of order $k$ at $\alpha$ is multiplied by $\alpha^k$ to give the paper’s residue coordinate.

### A tree without roots of unity

For a tree containing poles but no roots of unity, take the smallest $h\ge0$ for which there is a $\gamma\in\tau$ such that every pole in the tree reaches $\gamma$ in at most $h$ iterations of $P$. This root $\gamma$ is unique (Lemma 5.5). For each $1\le k\le m$, Definition 5.7 gives

$$
 \operatorname{dres}_\lambda(f,\tau,k)_\alpha=
 \begin{cases}
 \alpha^k\displaystyle\sum_{j=0}^{h}(T_jC)_k(\alpha),&P^h\alpha=\gamma,\\
 0,&\text{otherwise}.
 \end{cases}
$$

### A tree of roots of unity

Let $E$ be the cycle of elements of $\tau$ of order coprime to $p$, with $e=|E|$. The height of $\alpha$ is the least $j\ge0$ for which $P^j\alpha\in E$. Let $h$ be the greatest height of a pole in this tree. If $h=0$, the order-$k$ residue is just $c_k(\gamma)$ at each $\gamma\in E$ and zero elsewhere. For $h>0$ use the following cycle correction (Definitions 3.2, 3.5, 5.11 and 5.12).

First compute a normalized cycle array $b^{u}$ for a scalar parameter $u$ by descending order on $E$, initialized to zero above $\max(m,\lambda)$. At order $k\ge1$ put $t_k=p^{\lambda-k}$ and

$$
 B_k(\gamma)=C_k(\gamma)-w\sum_{s>k}v^s_{k,1}\,b^u_s(P\gamma),\qquad \gamma\in E.
$$

With this right-hand side, (3.5)–(3.7) read in normalized coordinates as

$$
 b^u_k(\gamma)=
 \begin{cases}
 \displaystyle\frac{\sum_{j=0}^{e-1}t_k^j B_k(P^j\gamma)}{t_k^e-1},& k\ne\lambda,\\[6pt]
 \displaystyle u+\frac1e\sum_{j=0}^{e-1}(j+1-e)B_k(P^j\gamma),& k=\lambda.
 \end{cases}
$$

The second case occurs only for positive $\lambda$. Write $\widetilde C=(T_1-I)b^0$ on $E$. For the outer level $H=\{\alpha\in\tau:\operatorname{height}(\alpha)=h\}$ define

$$
 A_k(\alpha)=\sum_{j=0}^{h-1}(T_j C)_k(\alpha),\qquad
 (J_h U)_k(\alpha)=w^{h-1}\sum_{s\ge k}v^s_{k,h-1}\,U_s(P^{h+e-1}\alpha),\quad \alpha\in H.
$$

Here $J_h$ takes a cycle array to the outer level. Use $u=\omega$, where $\omega=0$ for $\lambda\le0$. For $\lambda\ge1$ the residual average (5.4) is

$$
 \omega=\frac{1}{|H|}\sum_{\alpha\in H}\left(A_\lambda(\alpha)-
            (J_h(\widetilde C+b^0))_\lambda(\alpha)\right).
$$

In this expression $|H|=(p^h-p^{h-1})e$ and $P^{h+e-1}$ takes the same number of elements of $H$ to each point of $E$. The normalized residues in (5.6)–(5.7) are then

$$
 \alpha^{-k}\operatorname{dres}_\lambda(f,\tau,k)_\alpha=
 \begin{cases}
 A_k(\alpha)-(J_h(\widetilde C+b^\omega))_k(\alpha),&\alpha\in H,\\
 C_\lambda(\alpha)-\widetilde C_\lambda(\alpha),&\alpha\in E,\ k=\lambda\ge1,\\
 0,&\text{otherwise}.
 \end{cases}
$$

Thus in the resonant order $k=\lambda\ge1$ the test includes the cycle coordinates as well as the outer level.

## Depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) gives the hypothesis that $K$ has characteristic zero.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md) gives the order of an element of $K^\times$, used to define the cycle $E$ of a tree as its elements of order coprime to $p$.
- [Laurent polynomials](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tropical-varieties/laurent-poly.md) supplies the finite integer-exponent expansion for the component $f_\infty$.
- [Partial fraction decomposition over $\mathbb{C}$](../rat-func-partial-fractions-complex.md) illustrates the split linear factors; for the given algebraically closed field $K$, §2.1 (v1, pp. 4–5) uses the coefficients of these principal parts away from zero.

## Proof depends on

- The stable decompositions of §2 (Lemmas 2.1, 2.3 and 2.6, v1, pp. 5–6) separate the rational difference equation into Laurent trajectories and finite-pole trees.
- Proposition 5.2 (v1, p. 18) tests the Laurent component using the single residue vector indexed by its exponent trajectories.
- Proposition 5.8 (v1, pp. 19–20) tests a non-torsion component by transporting its pole coefficients to its outermost level.
- Proposition 5.17 (v1, pp. 23–28) tests a torsion component by the cycle-corrected residues, including the possible resonant order.

## Related results

- [Additive and multiplicative shift differences](https://github.com/facebookresearch/atlas-lean/pull/41873) use translations or multiplication of the variable by a scalar rather than the substitution $x\mapsto x^p$.
- [Two-shift summability of a bivariate partial fraction](https://github.com/facebookresearch/atlas-lean/pull/46210) concerns two independent translations rather than one Mahler endomorphism.

## Expansion

Formalize the rational summability criterion with the three residue conventions above and componentwise vanishing in each residue vector.

## Sources

- Carlos E. Arreche and Yi Zhang, [*Twisted Mahler discrete residues*](https://doi.org/10.1093/imrn/rnae238), *Int. Math. Res. Not. IMRN* 2024, no. 23, 14259–14288. Locators refer to [arXiv:2308.16765v1](https://arxiv.org/pdf/2308.16765v1): Theorem 1.1 on p. 3 and in §5.4 on p. 28; §§2–3, pp. 4–13, for trajectories, trees, transport coefficients and cycle sections; Definitions 5.1, 5.7 and 5.10–5.12 in §§5.1–5.3, pp. 17–22, for the residues.
