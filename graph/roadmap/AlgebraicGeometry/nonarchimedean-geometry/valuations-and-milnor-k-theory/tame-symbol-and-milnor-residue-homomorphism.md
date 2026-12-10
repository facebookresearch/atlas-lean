# Milnor residue homomorphism and tame symbol for discrete valuations

A discrete valuation $v$ on a field $F$ with residue field $\kappa(v)$ induces a unique graded residue homomorphism $\partial_v : K_n^M(F) \to K_{n-1}^M(\kappa(v))$ ($n \ge 1$), specializing in degree $2$ to the tame symbol.

Let $F$ be a field equipped with a discrete valuation $v : F^\times \twoheadrightarrow \mathbb{Z}$, valuation ring $\mathcal{O}_v$, unit group $\mathcal{O}_v^\times$, and residue field $\kappa(v)$ (writing $\bar{u} \in \kappa(v)^\times$ for the residue of $u \in \mathcal{O}_v^\times$). Then for every integer $n \ge 1$ there exists a unique group homomorphism

$$\partial_v : K_n^M(F) \longrightarrow K_{n-1}^M(\kappa(v))$$

such that for every uniformizer $\pi \in F^\times$ ($v(\pi) = 1$) and all units $u_1, \dots, u_n \in \mathcal{O}_v^\times$:

1. $\partial_v(\{\pi, u_2, \dots, u_n\}) = \{\bar{u}_2, \dots, \bar{u}_n\}$ (and $\partial_v(\{\pi\}) = 1 \in \mathbb{Z}$ for $n = 1$);
2. $\partial_v(\{u_1, \dots, u_n\}) = 0$.

In particular, $\partial_v$ is independent of the choice of uniformizer $\pi$. In degree $n = 2$, $\partial_v : K_2^M(F) \to \kappa(v)^\times$ is the **tame symbol**:

$$\partial_v(\{a, b\}) = \overline{(-1)^{v(a)v(b)}\, \frac{b^{v(a)}}{a^{v(b)}}} \in \kappa(v)^\times \qquad (a, b \in F^\times).$$

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Discrete valuation ring at a height-one prime](../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md)

## Proof depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Steinberg symbol identities and graded-commutativity of $K_*^M(F)$](steinberg-symbol-identities-in-milnor-k-theory.md)

## Sources

- John Milnor, *Algebraic $K$-theory and quadratic forms*, Inventiones Mathematicae 9 (1970), 318–344 ([doi:10.1007/BF01425486](https://doi.org/10.1007/BF01425486)), Lemma 2.1, pp. 322–324.
- Philippe Gille and Tamás Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Cambridge Studies in Advanced Mathematics 165, Cambridge University Press, 2017 ([doi:10.1017/9781316661277](https://doi.org/10.1017/9781316661277)), Proposition 7.1.4 and Remark 7.1.5, pp. 212–214.
