# Admissible form of the functional characteristics of a regular affine process

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$, and let $F(u) = \partial_t^+\phi(0, u)$ and
$R(u) = (R^Y(u), R^Z(u)) = \partial_t^+\psi(0, u)$ for $u = (v, w) \in \mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$, which exist by regularity and the
[extension of the exponents in time](extension-of-the-exponents-of-a-regular-affine-process.md). Then there are
[admissible parameters](admissible-parameters-of-an-affine-process.md) $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ such that, with $\beta_Z = (\beta^\top)_{JJ}$ and
$\beta^Y_i = ((\beta^\top)_{i1}, \dots, (\beta^\top)_{id})$ for $i \in I$,

$$
F(u) = \langle au, u\rangle + \langle b, u\rangle - c + \int_{D\setminus\{0\}}\bigl(e^{\langle u, \xi\rangle} - 1 - \langle u_J, \chi_J(\xi)\rangle\bigr)\,m(d\xi),
$$

$$
R^Y_i(u) = \langle\alpha_iu, u\rangle + \langle\beta^Y_i, u\rangle - \gamma_i + \int_{D\setminus\{0\}}\bigl(e^{\langle u, \xi\rangle} - 1 - \langle u_{J(i)}, \chi_{J(i)}(\xi)\rangle\bigr)\,\mu_i(d\xi)\quad (i \in I),\qquad R^Z(u) = \beta_Zw .
$$

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Extension of the exponents of a regular affine process in time](extension-of-the-exponents-of-a-regular-affine-process.md)

## Proof depends on

- [Lévy–Khintchine form of the generator of a regular process at a point of a nonnegative axis](generator-at-a-point-of-a-boundary-axis.md)

## Proof outline

The source proves this as Proposition 5.2, from $F(u) = \tilde Af_u(0)$ and $R_i(u) = \tilde Af_u(e_i)/f_u(e_i) - F(u)$ (its (3.15)–(3.16)), the linked Lévy–Khintchine form
at points of the axes, and Lemma 5.3. A proof must establish, as pages of their own:

- the identities (3.12)–(3.16) relating $F$ and $R$ to $\tilde Af_u$, from (2.2) and the semiflow equations (3.8)–(3.9);
- the reduction to $(m, n) = (1, 0)$ and the constraints there ($\tilde a = 0$ and $\int\chi\,dm \le \tilde b$ in the source's notation), and the comparison of the representations at $0$
  and at $e_i$ that gives the admissibility conditions (2.4)–(2.11);
- Lemma 5.3 on the smoothness of $F$ and $R^Y$ in the interior.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 3 ((3.10)–(3.16)), Section 5, Definition 5.1 and Proposition 5.2. Read in the publisher's open-access copy (Project Euclid).
