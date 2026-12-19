# A coefficient test for central skew Laurent polynomials

Let $R$ be an abelian group under addition with a biadditive multiplication and a two-sided identity $1$. Multiplication need not be associative. Let $\sigma:R\to R$ be an additive bijection with $\sigma(1)=1$. Write $S$ for the ring of finite sums $\sum_{i\in\mathbb Z} a_i X^i$ with $a_i\in R$, coefficientwise addition and multiplication extended biadditively from

$$
(a X^i)(b X^j)=\bigl(a\,\sigma^i(b)\bigr)X^{i+j}.
$$

Here negative powers of $\sigma$ iterate its inverse. For $T=R$ or $S$, the associator is $(x,y,z)=(xy)z-x(yz)$. Its middle and right nuclei $N_m(T)$ and $N_r(T)$ consist of those $t$ for which $(x,t,y)=0$ and $(x,y,t)=0$, respectively, for every $x,y\in T$. The center $Z(T)$ consists of elements commuting with all of $T$ whose insertion in any of the three positions makes every associator vanish.

Then $\sum_i a_iX^i$ belongs to $Z(S)$ if and only if every $a_i$ belongs to $N_m(R)\cap N_r(R)$ and, for every $i\in\mathbb Z$ and $b\in R$,

$$
a_i\,\sigma^i(b)=b a_i,\qquad \sigma(b a_i)=\sigma(b)a_i.
$$

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- Biadditive multiplication, integer iterates of a bijection and finitely supported coefficient families indexed by the integers.

## Proof depends on

- The description of the center by commutation and the middle and right nuclei (Proposition 2.1(iii)).
- Coefficient comparison, surjectivity of integer iterates and the associator formula for three monomials (4.6).

## Expansion

Separate the comparisons with constants and with $X$ from the associator conditions (4.1)–(4.3). For the converse, treat positive and negative iterates in (4.4) and check the monomial associators in (4.6) before passing to finite sums.

## Sources

- Per Bäck and Johan Richter, [*Simplicity of non-associative skew Laurent polynomial rings*](https://doi.org/10.1017/S0013091524000683), *Proc. Edinburgh Math. Soc.* **68** (2025), 1–15, §2.1, p. 2, equation (2.1), p. 5, §3, p. 6, and Proposition 4.2 with its proof, pp. 10–12.
