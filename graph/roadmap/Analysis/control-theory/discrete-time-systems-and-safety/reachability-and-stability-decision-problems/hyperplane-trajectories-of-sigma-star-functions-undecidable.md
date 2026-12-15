# The hyperplane trajectory problem for sigma-star functions is undecidable

**Theorem (Blondel, Bournez, Koiran and Tsitsiklis, Theorem 5.1).** The following problem is [undecidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md):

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
- Lemma 5.1 (Section 5, p. 454), using the construction in the proof of Lemma 4.2 (Section 4, p. 451).
- Turing machine immortality, Theorem 3.2 (Section 3, p. 449), citing Hooper 1966, pp. 219–234.

## Expansion

- Define the scalar saturation function $\sigma(x)=x$ for $|x|\leq 1$, $\sigma(x)=1$ for $x\geq 1$ and $\sigma(x)=-1$ for $x\leq -1$, and its componentwise extension (Section 2, p. 444).
- Define a $\sigma$-function $\mathbb R^n\to\mathbb R^{n'}$ as $x\mapsto\sigma(Ax+b)$ with $A\in\mathbb Q^{n'\times n}$ and $b\in\mathbb Q^{n'}$, and a $\sigma^*$-function as a composition of finitely many $\sigma$-functions (Section 2, p. 444; Section 4, p. 451).
- Define the Turing machine quintuple model with finite alphabet $\Sigma$ and finite state set $Q$: instructions $[q_i,s_j,s_k,D,q_l]$ specify the current state, scanned symbol, replacement symbol, tape-shift direction and new state; $D$ is a left-shift, right-shift or no-shift of the tape; no two instructions have the same first two entries, and the machine halts exactly in state $0$ (Section 3, pp. 448–449).
- Define its configuration space $\Sigma^\omega\times\Sigma^\omega\times Q$, where $\Sigma^\omega$ denotes infinite words over $\Sigma$, the first word records the scanned symbol and the symbols to its right, and the second records the symbols to its left, excluding the scanned symbol; define terminal configurations by internal state $0$ and the partial successor function, undefined on them (Section 3, pp. 448–449).
- Define a mortal configuration as one whose successive configurations eventually reach a terminal configuration, an immortal configuration otherwise, and a mortal Turing machine as one whose configurations are all mortal (Section 3, p. 449).
- Prove Lemma 5.1: for every $P\subseteq\mathbb R^2$ that is the Cartesian product of two finite unions of closed intervals, there exists a $\sigma^*$-function $Z_P:\mathbb R^2\to\mathbb R$ with $Z_P(x)=0$ for every $x\in P$ and $Z_P(x)>0$ for every $x\notin P$, using the construction in the proof of Lemma 4.2 (Section 5, p. 454).
- Prove that determining whether a Turing machine has an immortal configuration is undecidable, as stated in Theorem 3.2, citing Hooper's Turing machine immortality theorem (Section 3, p. 449; Hooper 1966, pp. 219–234).
- Prove Theorem 5.1 by the reduction from Turing machine immortality using Lemma 4.3 and Lemma 5.1 (Section 5, pp. 454–455).

## Sources

- Vincent D. Blondel, Olivier Bournez, Pascal Koiran and John N. Tsitsiklis, "The stability of saturated linear dynamical systems is undecidable", *Journal of Computer and System Sciences* 62(3), 2001, pp. 442–462, <https://doi.org/10.1006/jcss.2000.1737>; authors' copy at <http://web.mit.edu/people/jnt/Papers/J085-01-vb-satur.pdf>: Theorem 5.1, p. 454, and its proof, pp. 454–455; Lemma 5.1, p. 454; Lemma 4.3, pp. 452–453; Theorem 3.2, p. 449, citing reference [16], P. K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31, 1966, pp. 219–234; definitions in Section 2, p. 444, Section 3, pp. 448–449, and Section 4, p. 451.
