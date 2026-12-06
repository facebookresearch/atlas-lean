# Mark coordinates of the $p$-local Burnside factors

Let $G$ be finite, $p$ prime, and $R=A(G)_{(p)}$ with localized mark map
$m_{(p)}$. For a $p$-perfect subgroup $L\leq G$, set
$F_L=\{[H]:[O^p(H)]=[L]\}$, a set of $G$-conjugacy classes. The localization
$R[(\epsilon_L^G)^{-1}]$ at the Dress idempotent identifies as a unital ring
with $\epsilon_L^G R$, whose unit is $\epsilon_L^G$. Its mark map restricted
to $F_L$ is injective, with image exactly

$$
\{u\in\mathbb Z_{(p)}^{F_L}:\text{ the extension of }u\text{ by zero lies in }m_{(p)}(R)\}.
$$

In these coordinates the localization map takes $x\in R$ to
$(\phi_H(x))_{[H]\in F_L}$. The product of these localization maps over the
$G$-conjugacy classes of $p$-perfect subgroups is a ring isomorphism.

## Proof sketch

The map $x\mapsto\epsilon_L^G x$ is surjective onto $\epsilon_L^G R$,
with kernel $(1-\epsilon_L^G)R$. It takes $\epsilon_L^G$ to the unit of this
ring, so the induced map on localizations sends $x/(\epsilon_L^G)^n$ to
$\epsilon_L^G x$. Its inverse sends $\epsilon_L^G x$ to $x/1$, which is
well defined since $\epsilon_L^G$ becomes a unit. In mark coordinates this
projection multiplies by the indicator of $F_L$, retaining precisely those
coordinates. Conversely,
if the marks of $x$ vanish off $F_L$, the projection has the same marks as
$x$ and hence equals $x$. The idempotents are orthogonal and sum to $1$ by
their marks, so summing the factors inside $R$ inverts the product map.

## Depends on

- [Dress’s $p$-local Burnside idempotents](dress-p-local-burnside-idempotents.md)
- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)

## Proof depends on

- [Induced map on localizations away from an element](../../../../RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md)

## Sources

- Benjamin Böhme, *Multiplicativity of the idempotent splittings of the Burnside ring and the G-sphere spectrum*, Adv. Math. 347 (2019), 904–939 — [author version](https://arxiv.org/abs/1802.01938v3), Theorem 3.4, Corollary 3.7 and Remark 3.11.
