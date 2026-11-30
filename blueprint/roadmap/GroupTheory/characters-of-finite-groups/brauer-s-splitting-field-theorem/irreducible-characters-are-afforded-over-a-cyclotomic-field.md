# Irreducible characters are afforded over a cyclotomic field

Let $G$ be a finite group of exponent $n$, $K = \mathbb{Q}(\zeta_n)$, and $\varphi \colon K \to \mathbb{C}$ a ring homomorphism. Then every
irreducible complex character $\chi$ of $G$ is afforded over $K$: there is a representation $\sigma$ of $G$ on a finite-dimensional
$K$-vector space $W$ whose base change to $\mathbb{C}$ along $\varphi$ ([Base change of a representation](base-change-of-a-representation.md))
has character $\chi$.

## Depends on

- [Base change of a representation](base-change-of-a-representation.md)

## Expansion

This node is still to be broken down. A good expansion, following Isaacs's proof of (10.3), states and links:

- Brauer's induction theorem: $\chi = \sum_i a_i \operatorname{Ind}_{H_i}^G \psi_i$ with $a_i \in \mathbb{Z}$, subgroups $H_i \le G$ and linear
  characters $\psi_i$ of $H_i$ (for arbitrary subgroups, which suffices here, this is
  `BrauerInduction.exists_trace_eq_sum_zsmul_induced`);
- by [Induced linear characters are afforded over a cyclotomic field](induced-linear-characters-are-afforded-over-a-cyclotomic-field.md),
  each $\operatorname{Ind}_{H_i}^G \psi_i$ is the character of the base change of a representation over $K$, so by
  [Schur index divides multiplicities](schur-index-divides-multiplicities.md) the Schur index $m = m_K(\chi)$ divides each
  $\langle \chi, \operatorname{Ind}_{H_i}^G \psi_i \rangle$, hence divides $\langle \chi, \chi \rangle = 1$;
- as $K(\chi) = K$ (the values of $\chi$ are sums of $n$-th roots of unity) and $m = 1$, $\chi$ is afforded over $K$.

## Sources

- D. V. Pasechnik, *Splitting fields of real irreducible representations of finite groups*,
  [arXiv:2107.03452](https://arxiv.org/abs/2107.03452), Introduction ("A celebrated result by R. Brauer states that any complex
  irreducible character $\chi \in \operatorname{Irr}(G)$ of $G$ is afforded by an $F$-representation $\rho_\chi \colon G \to \operatorname{GL}_d(F)$,
  where $F = \mathbb{Q}(\zeta_n)$"), for the statement.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), (10.3) and its proof (cited, not read).
- J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42, Springer (1977), §12.3, Theorem 24 (cited, not read).
- R. Brauer, On the representation of a group of order g in the field of g-th roots of unity, Amer. J. Math. 67 (1945),
  461–471 (cited, not read).
