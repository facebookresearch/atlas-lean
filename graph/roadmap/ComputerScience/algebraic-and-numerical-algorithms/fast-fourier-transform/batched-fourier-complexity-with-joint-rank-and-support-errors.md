# Batched Fourier complexity with joint rank and support errors

For a finite abelian group $G$ of order $n\ge2$, call a field $K$ admissible for $G$ if $n$ is nonzero in $K$ and $K$ contains a primitive root of unity of order equal to the exponent of $G$. Write $\widehat G$ for the homomorphisms $G\to K^\times$. The forward transform is the matrix with row $\chi$, column $g$, and entry $\chi(g)$; the normalized inverse has row $g$, column $\chi$, and entry $n^{-1}\chi(-g)$.

A binary linear gate forms $au+bv$ from two input or prior gate wires, with coefficients in $K$. Each output is zero or a scaled available wire at no gate cost. Let $s(M)$ be the least number of such gates realizing a matrix $M$ (realization is equality of the actions on standard basis inputs). A regular binary feedback system with $S$ states has one such two-wire equation per state, now permitting any state or input wire, plus the same free readouts. In matrix form its equations are $z=Az+Bx$, $y=Cz+Dx$ with $\det(I-A)\ne0$, and its transfer is $D+C(I-A)^{-1}B$. The transfer with at most $S$ states is allowed to vary over $\overline K$. A matrix over $K$ is in their geometric border if, after scalar extension, every polynomial in the matrix entries vanishing on all such transfers also vanishes there.

There are absolute reals $c,\beta,\eta>0$ such that for each real $\varepsilon>0$ some $C>0$ has the following property. For every $J\ge1$, $n\ge2$ and field $K$, take a batch of $J$ abelian groups of order $n$, each admissible over $K$ as specified above. In each block independently choose the forward or normalized inverse direction and order the points and characters bijectively by $[n]$. Let $T$ be the $Jn$ by $Jn$ block diagonal matrix of these transforms; gates may mix wires across all blocks. Put $h=Jn$ and $\lambda=\sqrt{\log_2 n}$. Then

$$
c h\lambda\le s(T)\le C h(1+\log_2 n)^{1/2+\varepsilon}.
$$

Moreover, for each natural $S$, if the scalar extension of $T$ lies in the Zariski closure of matrices $A+B+Z$ over $\overline K$, where $A$ is a regular binary feedback transfer with at most $S$ states, $\operatorname{rank}(B)\le\beta h$ and $Z$ has at most $\eta h\,2^{\lambda/8}$ nonzero entries, then $c h\lambda\le S$. These two errors act on the whole matrix, including off-block entries; the closure is of the joint set of sums.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

- [Exact circuits and feedback transfers lie in the joint error border](exact-circuits-lie-in-the-joint-error-border.md)
- [Gate upper bound for batched Fourier transforms](gate-upper-bound-for-batched-fourier-transforms.md)
- [Joint border lower bound for Fourier batches of bounded order](joint-border-lower-bound-for-batches-of-bounded-order.md)
- [Joint border lower bound for Fourier batches of large order](joint-border-lower-bound-for-batches-of-large-order.md)

## Proof sketch

Choose $N\ge2$ with $\sqrt{\log_2 n}\ge1000$ for every $n\ge N$. For $n\ge N$ the large-order bound gives the robust lower bound with constants $c_1=\beta_1/128$, $\beta_1=2^{-100}/400$ and $\eta_1=1/4$, and for $2\le n\le N$ the bounded-order bound gives constants $c_2,\beta_2,\eta_2$. Take $c$, $\beta$ and $\eta$ to be the minima of the two choices: membership in the joint error border only gets easier with larger budgets, so the robust lower bound holds for every $n\ge2$, before $\varepsilon$ is chosen. For the exact lower bound, $T$ lies in the joint error border with $s(T)$ states and any nonnegative budgets. The upper bound is the batched gate upper bound.

## Sources

- OpenAI, complete Lean proof [`batchedFourierComplexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L91-L101), through [`batchedFourierComplexity_of_robustLower` and `batchedFourierComplexity_of_largeOrders`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L50-L82), of its [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311), which is this statement with [these definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L64-L290). The repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check it against the pinned statement with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
