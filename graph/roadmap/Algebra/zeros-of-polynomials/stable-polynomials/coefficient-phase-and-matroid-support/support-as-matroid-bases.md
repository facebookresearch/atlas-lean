# The support of a multiaffine half-plane polynomial is a matroid basis family

Fix a finite ground set $E$. Let $P\in\mathbb C[z_e:e\in E]$ be **nonzero**, homogeneous of degree $r$, and multiaffine (degree at most one in each variable separately). Suppose $P$ has the half-plane property: since $P\not\equiv0$, this means $P(z)\ne0$ whenever $\operatorname{Re}z_e>0$ for every $e\in E$. Write

$$
P(z)=\sum_{\substack{S\subseteq E\\ |S|=r}}a_S\prod_{e\in S}z_e,
\qquad \operatorname{supp}(P)=\{S\subseteq E:|S|=r,\ a_S\ne0\}.
$$

Then there is a matroid $M$ **on $E$**, of rank $r$, whose bases are exactly the members of $\operatorname{supp}(P)$. In particular, if $B,C$ are in the support and $e\in B\setminus C$, some $f\in C\setminus B$ satisfies $(B\setminus\{e\})\cup\{f\}\in\operatorname{supp}(P)$. The support records which coefficients are nonzero, not their values.

## Depends on

- Choe–Oxley–Sokal–Wagner, §2.1, equations (2.1)–(2.2) (arXiv v2, pp. 10–11), for the finite ground set, homogeneity, multiaffinity and the identification of a squarefree exponent with a subset of $E$.
- [A common phase for the nonzero coefficients](common-phase-of-the-coefficients.md) states the right-half-plane convention; unlike that theorem, the present one requires a nonempty support.
- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md), for bases, basis exchange and rank on a finite ground set.

## Proof depends on

- The authors deduce Theorem 7.1 from the exponent-exchange statement of Theorem 7.2 (v2, p. 46; proof pp. 46–48). That proof uses [A common phase for the nonzero coefficients](common-phase-of-the-coefficients.md) to normalize coefficients in the general homogeneous case.
- [Zero-one M-convex sets are matroid base sets](../../../../Combinatorics/matroid-theory/lorentzian-polynomials/exists-matroid-base-vectors-eq.md), for the identification of exchange on indicator vectors with exchange of bases. Here the needed single-element exchanges come from Theorem 7.2.

## Expansion

Apply exponent exchange to the indicator vectors of two supported monomials. Decreasing one coordinate and increasing the other replaces exactly one element of the first subset. Nonvanishing of the polynomial as a formal polynomial supplies at least one base, and homogeneity fixes the size of every base at $r$.

## Sources

- Y.-B. Choe, J. G. Oxley, A. D. Sokal and D. G. Wagner, [*Homogeneous multivariate polynomials with the half-plane property*](https://doi.org/10.1016/S0196-8858(03)00078-2), *Advances in Applied Mathematics* **32** (2004), nos. 1–2, 88–187. Locators refer to [arXiv:math/0202034v2](https://arxiv.org/pdf/math/0202034v2): §2.1, pp. 10–11, for the definitions; §7.1, Theorem 7.1 on p. 46 and its deduction there from Theorem 7.2.
