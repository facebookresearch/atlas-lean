# A computable environment that rewards deviation from a policy

Let $\mathcal A$ be a finite action alphabet with at least two elements and let $\mathcal E$ be a finite percept alphabet containing designated percepts $e^0$ and $e^1$ with rewards $0$ and $1$, respectively. Let $\pi:(\mathcal A\times\mathcal E)^*\to\mathcal A$ be a total policy whose graph predicate $\pi(h)=a$ on effectively encoded histories and actions is decidable by a multi-stack machine. For each action word $(a_1,\ldots,a_t)$ with $t\ge0$, generate a percept word in order. At cycle $i$, with $1\le i\le t$, output $e^0$ if every action through cycle $i$ agrees with $\pi$ on its preceding history, and output $e^1$ otherwise. Assign weight one to the resulting percept word and weight zero to every other percept word of length $t$. These weights are computable and form a lower semicomputable chronological conditional semimeasure with root weight one and equality in every one-step sum.

## Depends on

- [Lower semicomputable chronological conditional semimeasure](chronological-conditional-semimeasure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Jan Leike and Marcus Hutter, On the Computability of AIXI, Conference on Uncertainty in Artificial Intelligence (UAI), 2015, arXiv:1510.05572v1, proof of Theorem 14, p. 11.
