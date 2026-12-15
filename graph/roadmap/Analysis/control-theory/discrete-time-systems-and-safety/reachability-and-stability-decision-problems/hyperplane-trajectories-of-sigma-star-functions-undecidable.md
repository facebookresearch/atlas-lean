# The hyperplane trajectory problem for sigma-star functions is undecidable

The following problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md):

- Instance: a $\sigma^*$-function $f:\mathbb R^3\to\mathbb R^3$.
- Question: does there exist an initial point $x_0\in\mathbb R^3$ whose trajectory

$$
x_{t+1}=f(x_t)
$$

belongs to $\{0\}\times\mathbb R^2$ for every integer $t\geq 0$?

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Strong simulation of Turing machines by sigma-star functions in dimension two](strong-simulation-of-turing-machines-by-sigma-star-functions.md)

## Expansion

- Define an immortal configuration of a Turing machine as one from which repeated application of the successor function never reaches a terminal configuration (Section 3, p. 449).
- Prove that for every $P\subseteq\mathbb R^2$ that is the Cartesian product of two finite unions of closed intervals of $\mathbb R$ there is a $\sigma^*$-function $Z_P:\mathbb R^2\to\mathbb R$ with $Z_P(x)=0$ for all $x\in P$ and $Z_P(x)>0$ for all $x\notin P$ (Lemma 5.1, p. 454).
- Prove that it is undecidable whether a given Turing machine has an immortal configuration (used without proof in Blondel, Bournez, Koiran and Tsitsiklis, Theorem 3.2, p. 449, citing P. K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31, 1966, pp. 219–234).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Theorem 5.1, p. 454, and its proof, pp. 454–455; Lemma 5.1, p. 454; Lemma 4.3, pp. 452–453; Theorem 3.2, p. 449, citing reference [16], P. K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31, 1966, pp. 219–234; definitions in Section 2, p. 444, Section 3, pp. 448–449, and Section 4, p. 451.
