# Conjecture: lengths of optimal alignment windows

Use the i.i.d. local alignment model with penalties $(\mu,\delta)\in[0,\infty]^2$ such that the growth constant $a(\mu,\delta)<0$. Let $M_n$ be the maximum score among pairs of nonempty contiguous regions of the two length-$n$ prefixes, and let $q_*$ be the optimal deviation level posited by Conjecture 3. Arratia and Waterman's Conjecture 4 says that for every $\varepsilon>0$, with probability tending to one, **every** pair of regions attaining $M_n$ has both lengths in

$$\left[(2-\varepsilon)\frac{\log n}{r(q_*)},\ (2+\varepsilon)\frac{\log n}{r(q_*)}\right].$$

This is a conjecture about the maximizing regions, not a claim that a particular tie-breaking convention selects an optimal length. The authors explain its connection to the sharp score coefficient and the uniqueness of the deviation level in Conjectures 2 and 3.

## Depends on

- [I.i.d. letters from index 1](../iidletters.md)
- [Window](window.md)
- [Local score](local-score.md)
- [Growth constant](growth-const.md)
- [Local alignment with infinite penalties](infinite-penalties-for-local-alignment.md)
- [Rate function](rate.md)
- [Conjecture: unique optimal alignment deviation level](conjecture-unique-optimal-alignment-deviation-level.md)

## Expansion

Keep the simultaneous assertion for both lengths of every maximizing pair. If deriving the claim from the other conjectures, justify how the deviation-level separation controls all nearly competing windows as well as attaining a high score.

## Sources

- R. Arratia and M. S. Waterman, [A phase transition for the score in matching random sequences allowing deletions](https://doi.org/10.1214/aoap/1177005208), *Ann. Appl. Probab.* **4** (1994), 200–225, Section 2, Conjectures 2–4 (p. 206).
