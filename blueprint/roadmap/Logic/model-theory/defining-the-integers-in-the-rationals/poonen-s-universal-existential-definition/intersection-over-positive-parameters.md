# The intersection of the sets $T_{a,b}$ over positive $a, b$ is $\mathbb{Z}$

$$\bigcap_{a, b \in \mathbb{Q}_{>0}} T_{a,b} = \mathbb{Z}.$$

This is Poonen's Lemma 2.7. By Lemma 2.5, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$
contains $\mathbb{Z}$ for all $a, b > 0$. Since $\mathbb{Z} = \bigcap_p \mathbb{Z}_{(p)}$, it suffices
for the other inclusion that each prime $p$ ramifies in $H_{a,b}$ for some $a, b \in \mathbb{Q}_{>0}$.
Poonen takes $a = b = 7$ if $p = 2$, and, if $p > 2$, $a = p$ and $b \in \mathbb{Z}_{>0}$ with
$\operatorname{red}_p(b) \in \mathbb{F}_p^\times \setminus \mathbb{F}_p^{\times 2}$. The explicit
formula for the Hilbert symbol gives $(7, 7)_2 = (-1)^{\varepsilon(7)\varepsilon(7)} = -1$, as
$(7 - 1)/2 = 3$ is odd, and $(p, b)_p = \left(\frac{b}{p}\right) = -1$, so these algebras ramify at
$p$.

## Depends on

- [The sets $T_{a,b}$](integrality-sets.md)

## Proof depends on

- [$T_{a,b}$ is the set of rationals integral at the primes ramified in $H_{a,b}$](integrality-sets-at-ramified-primes.md), Lemma 2.5
- [Ramification of $H_{a,b}$ at a prime is detected by the Hilbert symbol](../../../../Algebra/associative-algebras/splitting-of-quaternion-algebras/ramification-and-the-hilbert-symbol.md)
- [Formula for the $p$-adic Hilbert symbol at an odd prime](../../../../NumberTheory/p-adic-numbers/hilbert-symbol/odd-formula/eq-formula-of-ne-two.md), for $(p, b)_p$
- [Formula for the $2$-adic Hilbert symbol](../../../../NumberTheory/p-adic-numbers/hilbert-symbol/two-formula/eq-formula-two.md), for $(7, 7)_2$

## Sources

- Bjorn Poonen, *Characterizing integers among rational numbers with a universal-existential
  formula*, Amer. J. Math. 131 (2009), no. 3, 675–682; author's version with the corrections of
  April 15, 2019 to the proof of Lemma 2.3, <https://math.mit.edu/~poonen/papers/ae.pdf>: Lemma 2.7
  and its proof, p. 4 (Lemma 2.6 in arXiv:math/0703907v1).
