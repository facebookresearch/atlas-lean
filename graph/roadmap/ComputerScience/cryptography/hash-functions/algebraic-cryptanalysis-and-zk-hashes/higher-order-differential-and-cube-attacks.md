# Higher-order differential vanishing and Dinur–Shamir cube attacks

Summing a Boolean polynomial $f(x, k)$ of algebraic degree $d$ over a $t$-dimensional affine subspace $a \oplus V \subseteq \mathbb{F}_2^n$ annihilates $f$ whenever $t > d$, and extracts its degree-$(d - t)$ superpoly in the secret key $k$ via cube summation.

Let $f : \mathbb{F}_2^n \to \mathbb{F}_2$ be a Boolean function of algebraic degree $d = \deg(f) \ge 0$. For a vector $a \in \mathbb{F}_2^n$, the first-order discrete derivative is $\Delta_a f(x) = f(x \oplus a) \oplus f(x)$, and for a $t$-dimensional linear subspace $V = \operatorname{span}_{\mathbb{F}_2}(a_1, \dots, a_t) \subseteq \mathbb{F}_2^n$, the $t$-th order derivative is

$$
\Delta_V f(x) = \bigoplus_{v \in V} f(x \oplus v).
$$

**Theorem (Lai, 1994; Dinur–Shamir, 2009).**

1. **Degree drop and vanishing (Lai, 1994):** For every $a \in \mathbb{F}_2^n$, $\deg(\Delta_a f) \le \deg(f) - 1$. By induction, for every $t$-dimensional subspace $V \subseteq \mathbb{F}_2^n$,

$$
\deg(\Delta_V f) \le \deg(f) - t,
$$

and in particular $\Delta_V f \equiv 0$ identically whenever $t > \deg(f)$, while $\Delta_V f$ is constant whenever $t = \deg(f)$.
2. **Cube attack superpoly identity (Dinur–Shamir, 2009):** Partition variables into public variables $v \in \mathbb{F}_2^m$ and secret key variables $k \in \mathbb{F}_2^\kappa$, and let $I \subseteq \{1, \dots, m\}$ be a cube index set of size $|I| = t$. Factor the ANF of $f(v, k)$ as $f(v, k) = t_I \cdot p_{S(I)}(v_{\bar{I}}, k) \oplus q(v, k)$, where $t_I = \prod_{i \in I} v_i$ does not divide any monomial of $q$ and the *superpoly* $p_{S(I)}$ is independent of $v_I$. Summing over the $2^t$-element cube $C_I$ (varying $v_I \in \mathbb{F}_2^t$ while fixing $v_{\bar{I}}$) recovers the superpoly exactly:

$$
\bigoplus_{v_I \in \mathbb{F}_2^t} f(v_I, v_{\bar{I}}, k) = p_{S(I)}(v_{\bar{I}}, k).
$$

When the superpoly $p_{S(I)}$ has exact degree $1$ in the secret key $k$ (a nonconstant affine linear function, in which case $t_I$ is called a *maxterm*), summing $2^t$ chosen-IV queries yields a nontrivial linear key-recovery equation in $k$.

## Proof sketch

By linearity of $\Delta_a$ over $\mathbb{F}_2$, it suffices to check a single multilinear monomial $m(x) = \prod_{i \in J} x_i$ of degree $|J|$. Expanding $m(x \oplus a) \oplus m(x) = \prod_{i \in J} (x_i \oplus a_i) \oplus \prod_{i \in J} x_i$ cancels the unique top-degree term $\prod_{i \in J} x_i$, leaving only monomials of degree at most $|J| - 1$. Induction on $t = \dim(V)$ using $\Delta_{V \oplus \langle a_t \rangle} f = \Delta_{a_t}(\Delta_V f)$ yields $\deg(\Delta_V f) \le d - t$, and $\Delta_V f \equiv 0$ for $t > d$. For the cube identity, over $\mathbb{F}_2^t$, $\bigoplus_{v_I \in \mathbb{F}_2^t} \prod_{i \in S} v_i$ equals $1$ if $S = I$ and $0$ for every proper subset $S \subsetneq I$ (since any missing variable $j \in I \setminus S$ pairs every assignment with an identical copy), annihilating $q$ and leaving $p_{S(I)}(v_{\bar{I}}, k)$.

## Depends on

- [Algebraic normal form and algebraic degree of a Boolean function](algebraic-normal-form-and-degree-of-boolean-functions.md)

## Proof depends on

- [Algebraic normal form and algebraic degree of a Boolean function](algebraic-normal-form-and-degree-of-boolean-functions.md)
- [Multilinear eq of eval on cube](../../../../Algebra/polynomials/multivariate-polynomials/multilinearization-of-multivariate-polynomials/multilinear-eq-of-eval-on-cube.md)

## Sources

- X. Lai, "Higher Order Derivatives and Differential Cryptanalysis", *Communications and Cryptography*, Kluwer Academic Publishers, 1994, pp. 227–233 ([DOI 10.1007/978-1-4615-2694-0_23](https://doi.org/10.1007/978-1-4615-2694-0_23)).
- I. Dinur and A. Shamir, "Cube Attacks on Tweakable Black Box Polynomials", *EUROCRYPT 2009*, LNCS 5479, Springer, 2009, Section 2, Theorem 1 ([DOI 10.1007/978-3-642-01001-9_16](https://doi.org/10.1007/978-3-642-01001-9_16)).
