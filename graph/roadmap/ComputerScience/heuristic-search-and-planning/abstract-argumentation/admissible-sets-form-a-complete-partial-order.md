# The admissible sets of an argumentation framework form a complete partial order

Let $\mathrm{AF}$ be an [argumentation framework](abstract-argumentation-framework.md). The admissible sets of $\mathrm{AF}$, ordered by inclusion, form a complete partial order, that is, a directed-complete partial order with a least element: the least element is $\emptyset$, and every directed family $\mathcal D$ of admissible sets has a least upper bound. Here *directed* means nonempty and containing an upper bound for each pair of its members, *directed-complete* means that every directed family has a least upper bound (Abramsky and Jung, Definitions 2.1.8 and 2.1.13), and every nonempty chain of admissible sets is directed.

## Proof

Let $\mathcal D$ be a directed family of admissible sets and put $U = \bigcup \mathcal D$. Any two arguments of $U$ occur together in some member of $\mathcal D$, by directedness, so they do not attack each other, and $U$ is conflict-free. Each argument of $U$ belongs to an admissible member $S$ of $\mathcal D$, and every attacker of it is attacked by a member of $S \subseteq U$, so it is acceptable with respect to $U$. Thus $U$ is admissible. Every upper bound of the family contains its union, so $U$ is the least upper bound, which is therefore the union. The empty set is admissible and is below every admissible set.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)

## Proof depends on

None.

## Sources

- S. Abramsky and A. Jung, "Domain Theory", in S. Abramsky, D. M. Gabbay and T. S. E. Maibaum (eds.), *Handbook of Logic in Computer Science*, vol. 3, Oxford University Press, 1994, pp. 1–168 (corrected electronic version), §2.1.4, Definition 2.1.8 (directed sets, with nonempty chains as examples), and §2.1.5, Definition 2.1.13 (directed-complete partial orders). These definitions specify the order-theoretic terminology.
- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.1: Theorem 11(1), which Dung states as "The set of all admissible sets of AF form a complete partial order with respect to set inclusion", and the definition of admissible sets (Definition 6).
