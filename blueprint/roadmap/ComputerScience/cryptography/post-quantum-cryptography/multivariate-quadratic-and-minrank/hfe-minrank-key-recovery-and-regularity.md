# Kipnis–Shamir MinRank characterization and degree of regularity of HFE

An HFE central polynomial of degree bound $D$ has quadratic-form rank at most $r = \lfloor \log_q(D - 1) \rfloor + 1$ over $\mathbb{F}_{q^n}$, reducing HFE key recovery to $\mathrm{MinRank}$ and bounding the degree of regularity independently of $n$.

Let $\mathcal{P} = S \circ \phi^{-1} \circ F \circ \phi \circ T$ be an HFE public key over $\mathbb{F}_q$ in $n$ variables with central degree bound $D \ge 2$, and set $r = \lfloor \log_q(D - 1) \rfloor + 1$ (so $q^{r-1} + 1 \le D \le q^r$). Over the extension field $\mathbb{F}_{q^n}$, write $\underline{X} = (X, X^q, \dots, X^{q^{n-1}})^{\mathsf T}$ and represent the homogeneous quadratic part of $F$ as $\underline{X}^{\mathsf T} \mathbf{F} \underline{X}$ for a symmetric matrix $\mathbf{F} \in \mathbb{F}_{q^n}^{n \times n}$.

**Theorem (Kipnis–Shamir, 1999; Faugère–Joux, 2003; Ding–Yang, 2013).**

1. **Low $Q$-rank MinRank reduction (Kipnis–Shamir):** Every nonzero entry of $\mathbf{F}$ lies in the top-left $r \times r$ submatrix (since $q^i + q^j \le D$ implies $i, j < r$), so $\operatorname{rank}(\mathbf{F}) \le r$. Writing the $n$ public quadratic matrices lifted to $\mathbb{F}_{q^n}$ as $\mathbf{P}_0, \dots, \mathbf{P}_{n-1}$ (obtained from Frobenius conjugates of the public map), there exists a nonzero vector $(u_0, \dots, u_{n-1}) \in \mathbb{F}_{q^n}^n$ corresponding to $S^{-1}$ such that

$$
\operatorname{rank}\!\left(\sum_{i=0}^{n-1} u_i \mathbf{P}_i\right) \le r,
$$

reducing HFE key recovery to $\mathrm{MinRank}(q^n, n, n, n, r)$ over $\mathbb{F}_{q^n}$.
2. **Degree-of-regularity upper bound (Ding–Yang, 2013):** For HFEv$-$ with $a \ge 0$ removed equations and $v \ge 0$ vinegar variables (where basic HFE is $a = v = 0$), the degree of regularity of the public polynomial system over $\mathbb{F}_q$ satisfies

$$
d_{\mathrm{reg}} \le \begin{cases} \dfrac{(q - 1)(r + v + a - 1)}{2} + 2 & \text{if } q \text{ is even and } r + a \text{ is odd}, \\[8pt] \dfrac{(q - 1)(r + v + a)}{2} + 2 & \text{otherwise}. \end{cases}
$$

For basic HFE ($a = v = 0$) over $\mathbb{F}_2$, this yields $d_{\mathrm{reg}} \le \lfloor r / 2 \rfloor + 2$, independent of $n$. Under the standard heuristic that the solving degree satisfies $d_{\mathrm{sol}} \approx d_{\mathrm{reg}}$, basic HFE with fixed $D$ is broken in polynomial time in $n$ by $F_4/F_5$ Gröbner-basis computation or Support-Minors MinRank solving.

## Proof sketch

Since $q^i + q^j \le D \le q^r$ implies $q^i, q^j < q^r$ for all terms of $F$, every index $i, j$ appearing in the quadratic part of $F$ satisfies $i, j \le r - 1$, confining the nonzero entries of $\mathbf{F}$ to its leading $r \times r$ block and proving $\operatorname{rank}(\mathbf{F}) \le r$. Because the secret linear map $T$ acts on $\underline{X}$ by an invertible Moore matrix $W_T$ over $\mathbb{F}_{q^n}$, the lifted public map is an $\mathbb{F}_{q^n}$-linear combination of Frobenius conjugates of $W_T^{\mathsf T} \mathbf{F} W_T$, so applying $S^{-1}$ recovers a matrix congruent to $\mathbf{F}$ of rank at most $r$. Ding and Yang lift the public system to $\mathbb{F}_{q^n}$ and construct nontrivial low-degree syzygies from the rank-$(r + v + a)$ quadratic-form matrix to establish the stated two-case upper bound on $d_{\mathrm{reg}}$.

## Depends on

- [Hidden Field Equations (HFE) multivariate trapdoor](hfe-hidden-field-equations-scheme.md)
- [The MinRank problem over a finite field](minrank-problem.md)
- [Kipnis–Shamir algebraic modeling of MinRank](kipnis-shamir-minrank-modeling.md)
- [Degree of regularity of a semi-regular sequence via Hilbert series](../groebner-basis-complexity/degree-of-regularity-hilbert-series-formula.md)
- [Gröbner-basis solving-degree complexity over finite fields](../groebner-basis-complexity/groebner-solving-degree-complexity.md)

## Proof depends on

- [Hidden Field Equations (HFE) multivariate trapdoor](hfe-hidden-field-equations-scheme.md)
- [The MinRank problem over a finite field](minrank-problem.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Macaulay matrix of a polynomial system](../groebner-basis-complexity/macaulay-matrix.md)
- [Degree of regularity of a semi-regular sequence via Hilbert series](../groebner-basis-complexity/degree-of-regularity-hilbert-series-formula.md)

## Sources

- A. Kipnis and A. Shamir, "Cryptanalysis of the HFE Public Key Cryptosystem by Relinearization", *CRYPTO 1999*, LNCS 1666, Springer, 1999, Sections 2–3 ([DOI 10.1007/3-540-48405-1_2](https://doi.org/10.1007/3-540-48405-1_2)).
- J.-C. Faugère and A. Joux, "Algebraic Cryptanalysis of Hidden Field Equation (HFE) Cryptosystems Using Gröbner Bases", *CRYPTO 2003*, LNCS 2729, Springer, 2003, Sections 3–4 ([DOI 10.1007/978-3-540-45146-4_3](https://doi.org/10.1007/978-3-540-45146-4_3)).
- J. Ding and B.-Y. Yang, "Degree of Regularity for HFEv and HFEv-", *PQCrypto 2013*, LNCS 7932, Springer, 2013, Theorem 1 ([DOI 10.1007/978-3-642-38616-9_4](https://doi.org/10.1007/978-3-642-38616-9_4)).
