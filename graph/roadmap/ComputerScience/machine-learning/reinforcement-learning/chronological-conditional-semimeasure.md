# Lower semicomputable chronological conditional semimeasure

Let $\mathcal A$ and $\mathcal E$ be finite nonempty action and percept alphabets. A lower semicomputable chronological conditional semimeasure assigns a weight $\nu(v\parallel u)\in[0,1]$ to every percept word $v$ and action word $u$ with $|u|=|v|$. If $\lambda$ denotes the empty word, the root weight satisfies $\nu(\lambda\parallel\lambda)\le 1$. For every such pair and each $a\in\mathcal A$, the weights satisfy

$$
\sum_{e\in\mathcal E}\nu(ve\parallel ua)\le\nu(v\parallel u),
$$

where juxtaposition denotes appending a symbol. For an infinite action stream, the weight of a percept prefix uses only the action prefix of the same length. Using fixed effective encodings of finite words, tuples, and rationals with decidable ranges, the strict rational cut $\{(u,v,q): |u|=|v|,\ q\in\mathbb Q,\ q<\nu(v\parallel u)\}$ must be $\Sigma^0_1$. If the root weight is one and every one-step inequality is an equality, the cylinder weights define a probability measure for each fixed infinite action stream.

## Depends on

- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

None.

## Sources

- Jan Leike and Marcus Hutter, On the Computability of AIXI, Conference on Uncertainty in Artificial Intelligence (UAI), 2015, arXiv:1510.05572v1, Definition 1 and Sections 2.4–2.5, pp. 4–5.
