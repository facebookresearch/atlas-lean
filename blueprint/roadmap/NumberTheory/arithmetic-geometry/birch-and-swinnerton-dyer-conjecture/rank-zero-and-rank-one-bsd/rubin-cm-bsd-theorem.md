# Rubin's theorem on the Birch and Swinnerton-Dyer conjecture for CM elliptic curves

For an elliptic curve $E/\mathbb{Q}$ with complex multiplication by $\mathcal{O}_K$ and $L(E, 1) \ne 0$, both $E(\mathbb{Q})$ and $\text{Ш}(E/\mathbb{Q})$ are finite, and the $p$-part of the strong Birch and Swinnerton-Dyer formula holds for every prime $p \nmid |\mathcal{O}_K^\times|$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ with complex multiplication by the ring of integers $\mathcal{O}_K$ of an imaginary quadratic field $K$. Suppose $L(E, 1) \ne 0$. Then:

1. both $E(\mathbb{Q})$ and the Shafarevich–Tate group $\text{Ш}(E/\mathbb{Q})$ are finite;
2. for every rational prime $p$ not dividing $|\mathcal{O}_K^\times|$ (in particular every $p \ge 5$, and also $p = 3$ whenever $K \ne \mathbb{Q}(\sqrt{-3})$), the $p$-adic valuation of $|\text{Ш}(E/\mathbb{Q})|$ matches the strong BSD formula:

$$
v_p\bigl(|\text{Ш}(E/\mathbb{Q})|\bigr) = v_p\left(\frac{L(E, 1)}{\Omega_E} \cdot \frac{|E(\mathbb{Q})_{\mathrm{tors}}|^2}{\prod_\ell c_\ell}\right).
$$

## Expansion

Decompose the proof following Rubin (1987) and Rubin (1991, §§10–11):

- finiteness of $\text{Ш}(E/\mathbb{Q})$ via the elliptic-unit Euler system bounding $|\text{Ш}(E/\mathbb{Q})[p^\infty]|$ at all primes $p$ and showing $\text{Ш}(E/\mathbb{Q})[p^\infty] = 0$ for almost all $p$ (Rubin 1987, Theorem A);
- descent from Rubin's Iwasawa main conjecture for $K$ to the exact $p$-part of strong BSD at primes $p \nmid |\mathcal{O}_K^\times|$ splitting in $K$, via Yager's theorem and the Katz $p$-adic $L$-function interpolating $L(\bar{\psi}_E, 1)/\Omega_E$ (Rubin 1991, §11);
- deduction of the exact $p$-part of strong BSD for all primes $p \nmid |\mathcal{O}_K^\times|$ (including inert and ramified primes) from the finite-level elliptic-unit Euler system and Kummer descent on the division fields $K(E[\mathfrak{a}])$ (Rubin 1991, §§10–11, Theorem 11.1).

## Depends on

- [Deuring's theorem on L-functions of CM elliptic curves](deuring-cm-l-function-theorem.md), for CM elliptic curves and $L(E, s) = L(\psi_E, s)$
- [Strong Birch and Swinnerton-Dyer conjecture](../invariants-and-conjecture/strong-bsd-conjecture.md), for the strong BSD leading-coefficient formula
- [Néron differential and real period of an elliptic curve over Q](../invariants-and-conjecture/neron-differential-and-real-period.md), for $\Omega_E$
- [Local Tamagawa number of an elliptic curve](../invariants-and-conjecture/local-tamagawa-number.md), for the Tamagawa numbers $c_\ell$
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for $\text{Ш}(E/\mathbb{Q})$

## Proof depends on

- [Coates–Wiles theorem for CM elliptic curves](coates-wiles-theorem.md), giving $\operatorname{rk} E(\mathbb{Q}) = 0$ when $L(E, 1) \ne 0$
- [Rubin's Iwasawa main conjecture for imaginary quadratic fields](rubin-iwasawa-main-conjecture-cm.md), providing the Iwasawa main conjecture for $K$ via elliptic units
- [Finiteness of the n-Selmer group of an elliptic curve](../mordell-weil-and-descent/finiteness-of-elliptic-selmer-group.md), for the $p$-descent Selmer structure of $E$

## Sources

- Karl Rubin, [*Tate–Shafarevich groups and $L$-functions of elliptic curves with complex multiplication*](https://doi.org/10.1007/BF01388984), Invent. Math. 89 (1987), 527–559, Theorem A, p. 528.
- Karl Rubin, [*The "main conjectures" of Iwasawa theory for imaginary quadratic fields*](https://doi.org/10.1007/BF01239508), Invent. Math. 103 (1991), 25–68, Theorem 11.1, p. 65.
