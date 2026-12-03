# Irrevocable matroid prefix rules

Fix $n \in \mathbb N$ labels $\{0, \dots, n-1\}$, a measurable space of seeds and a measurable space of side information. A weight vector is a map $w$ from the labels to $\mathbb R$, and an arrival order is a permutation $\pi$ of the labels, $\pi(k)$ being the label that arrives at the zero-based rank $k$. The prefix at rank $k$ is the sequence

$$\bigl((\pi(0), w(\pi(0))), \dots, (\pi(k), w(\pi(k)))\bigr) \in \bigl(\{0, \dots, n-1\} \times \mathbb R\bigr)^{k+1}$$

of the labelled weights through rank $k$, the current one included.

A *prefix rule* is a family of Boolean decisions $\mathrm{decide}_k(r, s, p)$, one for each rank $k < n$, of a seed $r$, side information $s$ and a prefix $p \in (\{0, \dots, n-1\} \times \mathbb R)^{k+1}$, each jointly measurable in $(r, s, p)$, where every set of labels is measurable and $\mathbb R$ carries its Borel sets.

## Remarks

The source's models (the pinned `MatroidProphet.lean`, lines 18–87, and `MatroidSecretary.lean`, lines 102–231) fix a finite matroid on the labels and let an online rule decide at each rank from its seed, its permitted information and the history of labelled actual weights through that rank: with a bit-string seed and one sample per label for the one-sample prophet inequality (the manuscript's Theorem 1.1), with a seed-selected observation mask and a hidden weight vector (Proposition 2.1), and with a seed-selected prefix of a uniformly random order observed for training (Corollary 7.1). On a finite matroid with a fixed finite ground set, an online choice is a jointly measurable deterministic function of its permitted seed, observed sample or training prefix, and actual arrival prefix including the current label and weight. It cannot use future arrivals, and implements an independent accepted set by irrevocable Boolean decisions. A label observed for training is not also selected by a subsequent rule that excludes observed labels. The offline comparator is the maximum of the weights of the independent sets, with the empty set allowed. Separate models prescribe either one sample per ground label, an observation mask and a hidden vector, or a uniformly permuted training prefix; none lets an online rule inspect hidden actual weights of unarrived labels.

The accepted set of a prefix rule after $t$ arrivals is the set of labels $\pi(k)$, for the ranks $k < t$ whose own decision accepts. A later time only adds labels, so acceptance is irrevocable, and orders and weights that agree on the first $t$ labelled weights give the same accepted set at time $t$. A rule is feasible on a matroid whose ground set is all the labels when, for every seed, every allowed side information, every nonnegative weight vector, every order and every time, its accepted set is independent; the total weight it then accepts is at most the offline optimum, the maximum weight of an independent set, the empty set included. A one-sample rule takes a weight vector, the sample, as side information and is feasible for every nonnegative sample; a hidden-vector rule rejects the labels of a seed-selected mask and sees, as side information, the weights on the mask, with zero elsewhere; a secretary rule rejects the arrivals of a seed-selected training prefix and has no side information, its experiment drawing a uniform reference order independent of the seed with which the actual order agrees, almost surely, on the training prefix.

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidProphet.lean#L18-L87)
- [Pinned model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatroidSecretary.lean#L102-L231)
- [Pinned manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary* (OpenAI, 23 September 2026): Theorem 1.1, Proposition 2.1 and Corollary 7.1
