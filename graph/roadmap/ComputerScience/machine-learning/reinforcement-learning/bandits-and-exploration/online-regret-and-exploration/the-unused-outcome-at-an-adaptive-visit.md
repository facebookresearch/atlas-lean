# The unused outcome at an adaptive visit

Work on a probability space with law $\mathbb P$. Let $S$ and $A$ be finite nonempty
state and action sets. For each $(s,a)$ let $\nu_{s,a}$ be a probability law on
$[0,1]\times S$ for a reward and the next state, with the Borel and discrete
$\sigma$-algebras, respectively. The two components need not be independent.

Draw a table of mutually independent pairs $Y_i^{s,a}=(R_i^{s,a},X_i^{s,a})$,
$i=1,2,\ldots$, with law $\nu_{s,a}$ in row $(s,a)$. Let the random seed $U$ be
independent of the whole table. Start at a fixed state $s_1$. At each step $t\ge 1$,
choose $a_t$ as a measurable function of $U$ and the observed history
$H_t=(s_1,(a_k,r_k,s_{k+1})_{k=1}^{t-1})$, with $H_1=(s_1)$.
Write $N_t(s,a)$ for the number of visits to $(s,a)$ strictly before step $t$. Read

$$
(r_t,s_{t+1})=Y_{N_t(s_t,a_t)+1}^{s_t,a_t}.
$$

Given $U$, $H_t$ and the current state and action, this next unused entry has
conditional law $\nu_{s_t,a_t}$. Explicitly, for every $t\ge 1$, every event
$F\in\sigma(U,H_t,s_t,a_t)$ and every measurable $B\subseteq[0,1]\times S$,

$$
\mathbb P\bigl(F\cap\{(r_t,s_{t+1})\in B\}\bigr)=\int_F \nu_{s_t,a_t}(B)\,d\mathbb P.
$$

## Depends on

- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional law specified by the joint measure](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-law-by-joint-measure.md)

## Proof depends on

- [Independent tuples on disjoint index sets](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md)
- [Dynkin's π–λ theorem](../../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md) for extending agreement on rectangles

## Expansion

For a fixed list of state-action pairs through step $t$, identify which entries
are needed to tell whether that list occurs. Keep the seed in the history.

## Sources

- ATLAS, [Regret against the optimal average reward](regret-against-optimal-average-reward.md), for the learning algorithm in an unknown MDP only (not read; unverified). The statement is derived here.
