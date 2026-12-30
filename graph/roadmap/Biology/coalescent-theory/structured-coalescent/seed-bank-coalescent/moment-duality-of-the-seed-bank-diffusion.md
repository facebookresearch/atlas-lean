# Moment duality of the seed-bank diffusion

Fix real parameters $c,K>0$. Let $(X_t,Y_t)_{t\ge0}$ be a [Seed-bank diffusion](seed-bank-diffusion.md) with these parameters. Let $(N_t,M_t)_{t\ge0}$ be the block-counting process of the [seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md) with the same parameters, taking values in $\mathbb N_0^2$, where $\mathbb N_0=\{0,1,\ldots\}$.

Write $\mathbb E_{x,y}$ for expectation when $(X_0,Y_0)=(x,y)$, and $\mathbb E^{n,m}$ for expectation when $(N_0,M_0)=(n,m)$. For every $(x,y)\in[0,1]^2$, every $n,m\in\mathbb N_0$, and every $t\ge0$,

$$
\mathbb E_{x,y}\bigl[X_t^nY_t^m\bigr]
=
\mathbb E^{n,m}\bigl[x^{N_t}y^{M_t}\bigr].
$$

Powers are interpreted as monomials: an exponent zero gives the constant $1$, including when the base is zero.

## Depends on

- [Seed-bank diffusion](seed-bank-diffusion.md)
- [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md)

## Proof depends on

- [Discrete generator and limiting seed-bank operator](discrete-generator-and-limiting-seed-bank-operator.md).
- The block-counting process of [Seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md).
- The proof of Theorem 2.8 in Section 2.2 of the source.
- Uniqueness in law of solutions of the seed-bank diffusion equations, which the source obtains from the result it cites as Ethier–Kurtz, Chapter 8, Proposition 2.4; see [Uniqueness for martingale problems on a metric space by duality](../../../../Probability/markov-chains/martingale-problems/uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md).

## Expansion

Extract the generator calculation on $(x,y)\mapsto x^ny^m$ and the argument passing from generator duality to the moment identity from the proof of Theorem 2.8. State each proof step on its own dependency page, including the cases of zero exponents.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.2, Definition 2.7 and Theorem 2.8.
