# Semimartingale characteristics of a regular affine process

Let $X = (Y, Z)$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with
[admissible parameters](admissible-parameters-of-an-affine-process.md) $(a, \alpha, b, \beta, c, \gamma, m, \mu)$, given by the
[admissible form of its functional characteristics](admissible-form-of-the-functional-characteristics.md), and use the truncation function $\chi$ and index notation of the
admissible parameters. Take the càdlàg modification of $X$ with respect to the augmented filtration $(\mathcal F_t)_{t \ge 0}$, and let $\tau_X = \inf\{t \ge 0 : X_t = \Delta\}$ be its killing time. Then $X$ is a semimartingale under every $\mathbb P^x$ in the source's convention that the $\mathbb{R}^d$-valued killed process $X_t \mathbf{1}_{\{t < \tau_X\}}$ is a semimartingale. If $X$ is conservative, that is $p_t(x, D) = 1$ for all $t$ and $x$, then under every $\mathbb P^x$ it has the
characteristics $(B, C, \nu)$ relative to the truncation function $\chi$:

$$
B_t = \int_0^t(\tilde b + \tilde\beta X_s)\,ds,\qquad C_t = 2\int_0^t\Bigl(a + \sum_{i=1}^m\alpha_iY^i_s\Bigr)ds,\qquad \nu(dt, d\xi) = \Bigl(m(d\xi) + \sum_{i=1}^mY^i_t\,\mu_i(d\xi)\Bigr)dt,
$$

where $\tilde b = b + \int_{D\setminus\{0\}}(\chi_I(\xi), 0)\,m(d\xi) \in D$ and $\tilde\beta \in \mathbb{R}^{d\times d}$ has entries

$$
\tilde\beta_{kl} = \beta_{kl} + (1 - \delta_{kl})\int_{D\setminus\{0\}}\chi_k(\xi)\,\mu_l(d\xi)
$$

for $l \in I$ and
$\tilde\beta_{kl} = \beta_{kl}$ for $l \in J$, $1 \le k \le d$. Conversely, if $X'$ is a $D$-valued semimartingale on a filtered probability space with $X'_0 = x$ almost surely whose characteristics are
given by these formulas with $X'$ in place of $X$, then the law of $X'$ is $\mathbb P^x$.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

- [The exponents of a regular affine process solve the generalized Riccati equations](exponents-of-a-regular-affine-process-solve-the-riccati-equations.md)
- [Feller property and generator of a regular affine process](feller-property-and-generator-of-a-regular-affine-process.md)

## Proof outline

The source proves this in its Section 10.2. A proof must establish, as pages of their own or derived arguments:

- the semimartingale property:

    $$
    t \mapsto \exp(\phi(T - t, u) + \langle\psi(T - t, u), X_t\rangle)\mathbf 1_{\{t < \tau_X\}}
    $$

    is a $\mathbb P^x$-martingale on $[0, T]$, so that suitable functions of $Y$ and of
    $e^{-\beta_Z(T - t)}Z$ are semimartingales, with linear independence of $\psi_Y(t, (e_i, 0))$ for small $t$, and localization (the source cites Jacod and Shiryaev, Proposition I.4.25);

- the characteristics in the conservative case, from the martingale problem for the generator on $C^2_c(D)$ and the identification of characteristics through it (Jacod and
  Shiryaev's correspondence between characteristics and martingale problems);
- the converse, uniqueness in law for semimartingales with these characteristics, from the uniqueness of the regular affine semigroup with the given parameters.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Theorem 2.12 with (2.20)–(2.24), Remark 2.13, and its proof in Section 10.2. Read in the publisher's open-access copy (Project Euclid).
