# Induced linear characters are afforded over a cyclotomic field

Let $G$ be a finite group of exponent $n$, $K = \mathbb{Q}(\zeta_n)$ the $n$-th cyclotomic field, and $\varphi \colon K \to \mathbb{C}$ a ring
homomorphism. Let $H \le G$ be a subgroup and $\psi \colon H \to \mathbb{C}^\times$ a homomorphism. Then there is a representation
$\sigma$ of $G$ on a finite-dimensional $K$-vector space $W$ whose base change to $\mathbb{C}$ along $\varphi$
([Base change of a representation](base-change-of-a-representation.md)) has the character of $\operatorname{Ind}_H^G \psi$:
$\varphi\big(\operatorname{tr} \sigma(g)\big) = |H|^{-1} \sum_{x \in G,\ x^{-1} g x \in H} \psi(x^{-1} g x)$ for every $g \in G$.

Proof. Every $\psi(h)$ is an $n$-th root of unity, as $h^n = 1$, and $\varphi$ maps the $n$-th roots of unity of $K$ bijectively onto
those of $\mathbb{C}$. So $\psi = \varphi \circ \psi_K$ for a homomorphism $\psi_K \colon H \to K^\times$. Take $W = \operatorname{Ind}_H^G K_{\psi_K}$, with
$K_{\psi_K}$ the one-dimensional representation of $H$ by $\psi_K$: by
[Character of an induced representation](character-of-an-induced-representation.md) its character is the Frobenius formula for
$\psi_K$, whose image under $\varphi$ is the formula for $\psi$, and by
[Base change of a representation](base-change-of-a-representation.md) that is the character of its base change.

## Depends on

- [Base change of a representation](base-change-of-a-representation.md)

## Proof depends on

- [Character of an induced representation](character-of-an-induced-representation.md)
- [Base change of a representation](base-change-of-a-representation.md)

## Sources

- D. V. Pasechnik, *Splitting fields of real irreducible representations of finite groups*,
  [arXiv:2107.03452](https://arxiv.org/abs/2107.03452), Introduction ("Standard algorithms such as J. Dixon's algorithm for
  constructing complex, and real, irreducible representations ... do induction from 1-dimensional representations of
  subgroups of $G$, which are defined over $F$", with $F = \mathbb{Q}(\zeta_n)$).
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press (1976); Dover reprint (1994), the proof of (10.3) (cited, not read).
