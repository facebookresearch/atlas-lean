# Lévy–Khintchine form of the generator of a regular process at a point of a nonnegative axis

Let $X$ be a [regular](regular-affine-process.md) Markov process on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with semigroup $(P_t)$, write $\tilde Af_u(x) = \partial_t^+P_tf_u(x)|_{t=0}$ for
$u \in \mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$ and $x \in D$, and use the index sets $I$, $J$, $I(i)$, $J(i)$ and the truncation function $\chi$ of the
[admissible parameters](admissible-parameters-of-an-affine-process.md). Let $i \in I$ and $r \ge 0$. Then there are a symmetric positive semidefinite matrix
$\alpha(i, r) = (\alpha_{kl}(i, r))_{k,l \in J(i)}$, a vector $\beta(i, r) \in \mathbb{R}^d$ with $\beta_{I(i)}(i, r) \in \mathbb{R}_+^{m-1}$, a number $\gamma(i, r) \ge 0$ and a nonnegative Borel measure $\nu(i, r; d\xi)$ on
$D \setminus \{re_i\}$ with

$$
\int_{D\setminus\{re_i\}}\bigl(\langle\chi_{I(i)}(\xi - re_i), \mathbf 1\rangle + \|\chi_{J(i)}(\xi - re_i)\|^2\bigr)\,\nu(i, r; d\xi) < \infty
$$

such that for all $u \in \mathcal U$

$$
\frac{\tilde Af_u(re_i)}{f_u(re_i)} = \langle\alpha(i, r)u_{J(i)}, u_{J(i)}\rangle + \langle\beta(i, r), u\rangle - \gamma(i, r) + \int_{D\setminus\{re_i\}}\bigl(e^{\langle u, \xi - re_i\rangle} - 1 - \langle u_{J(i)}, \chi_{J(i)}(\xi - re_i)\rangle\bigr)\,\nu(i, r; d\xi).
$$

For $j \in J$ and $s \in \mathbb{R}$ the same holds at the point $se_j$ with $\alpha(j, s) = (\alpha_{kl}(j, s))_{k,l \in J}$ symmetric positive semidefinite, $\beta(j, s) \in D$, $\gamma(j, s) \ge 0$, the
integrability condition with $\chi_I$ and $\chi_J$ in place of $\chi_{I(i)}$ and $\chi_{J(i)}$, and $u_J$, $\chi_J$ in place of $u_{J(i)}$, $\chi_{J(i)}$ in the formula.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)

## Proof depends on

None among the pages here.

## Proof outline

The source proves the first statement as Lemma 4.1 in four steps, after Stroock–Varadhan (its reference [88], Theorem 9.5.1), and the second as
Lemma 4.2 by the same argument. A proof must establish:

- the decomposition of $(P_tf_u(x) - f_u(x))/t$ into a quadratic part and an integral against $p_t(x, \cdot)/t$, and the tightness of these measures off $x$ as $t \downarrow 0$;
- the limit along a subsequence, the uniqueness of the Lévy–Khintchine representation (the source's reference [79], Theorem 8.1), and the sign and support
  constraints from the geometry of $D$, which make only $u_{J(i)}$ appear in the quadratic term.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 4, Lemmas 4.1 and 4.2 with (4.1)–(4.5) and (4.30)–(4.33). Read in the publisher's open-access copy (Project Euclid).
