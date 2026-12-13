# Joint border lower bound for Fourier batches of large order

Use the Fourier blocks, batch matrices and joint error border of [batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md), and put $\beta_0=2^{-100}/400$.

**Theorem.** Let $J\ge1$ and $n\ge2$ be naturals with $\sqrt{\log_2 n}\ge1000$, $K$ a field, $B_1,\dots,B_J$ Fourier blocks of order $n$ over $K$ with batch matrix $T$, and $S$ a natural number, and put $h=Jn$ and $\lambda=\sqrt{\log_2 n}$. If $T$ is in the joint error border with at most $S$ states, rank budget $\beta_0h$ and support budget $\tfrac14h\,2^{\lambda/8}$, then

$$
\frac{\beta_0}{128}\,h\lambda\le S.
$$

The constants are absolute: they do not depend on $J$, $n$, $K$, the groups or the directions, and the feedback system and both errors may mix all blocks.

## Depends on

- [Batched Fourier transforms and the joint error border](batched-fourier-transforms-and-the-joint-error-border.md)

## Proof depends on

None.

## Expansion

Break out the delay dilation of a joint border point into a rank and support budget for its repetition, the augmentation by identity columns, the choice of $d$ with its two budget estimates, and the rank and support obstruction for lists of Fourier input–output blocks. State the spectral placement price over an algebraically closed field and the three laws it satisfies on their own pages, together with the theorem that such a price exists over every field.

- Delay dilation: for every natural $d$, the $d$-fold block-diagonal repetition of the image of a joint error border point with $S$ states, rank budget $r$ and support budget $t$ lies, over $\overline K$, in the Zariski closure of the sums $B'+U$ with $\operatorname{rank}B'\le S+\lfloor r\rfloor d$ and at most $hd^3 2^d+td$ nonzero entries in $U$.
- Augmentation: adjoining identity columns turns this repetition into the block-diagonal list of $Jd$ matrices $(I_n\mid T_j^{\mathsf T})$, block $j$ taken $d$ times, in the same closure with $hd$ more allowed nonzero entries.
- Budgets: for $d=\lfloor\lambda/64\rfloor$ and $S<\tfrac{\beta_0}{128}h\lambda$, the rank budget is at most $2^{-100}(Jd)n/200$ and the support budget is at most $(Jd)n\,2^{\lambda/8}$.
- The obstruction: for an algebraically closed field $F$ with a ring homomorphism from $K$ and every nonempty list of Fourier blocks of order $n$ over $K$ with $\sqrt{\log_2 n}\ge1000$, the block-diagonal list of their matrices $(I_n\mid T_j^{\mathsf T})$, mapped to $F$, is outside the Zariski closure of the sums $B'+U$ with $\operatorname{rank}B'\le2^{-100}mn/200$ and at most $mn\,2^{\lambda/8}$ nonzero entries in $U$, where $m$ is the length of the list. It uses a spectral placement price on the plane over the algebraic closure, with its flat diagonal, rectangle and Fourier saturation laws.

## Sources

- OpenAI, complete Lean proof [`large_batch_lower`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedLargeOrders.lean#L17-L56), applied in the proof of [`batchedFourierComplexity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedTheorem.lean#L91-L101) to the price of [`matrix_spectral_plane`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L67-L70) over the algebraic closure through [`tangentPlane_fourierPlaneLaws`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/RadialPlaneLaws.lean#L62-L65). With that price, `large_batch_lower` is this statement. The steps are [`jointError_repeated`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedRepetition.lean#L115-L133), [`jointError_augmented_repeat`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedAugment.lean#L101-L111), [the delay length and budget estimates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedDelayBounds.lean#L10-L58) and [`batch_rank_sparse_obstruction`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/BatchedBlockDetection.lean#L17-L99). The repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check `batchedFourierComplexity` with only the axioms `propext`, `Quot.sound` and `Classical.choice`.
