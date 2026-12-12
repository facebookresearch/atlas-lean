# Truncation strategies in matching markets

When a woman's beliefs about the other agents' preferences are symmetric across men, under men-proposing deferred acceptance every ranking she could submit is weakly dominated, in the sense of first-order stochastic dominance, by a truncation of her true preference list.

**Setting.** A marriage market has finite sets $M$ and $W$ and strict preferences, and the matching is chosen by men-proposing deferred acceptance applied to reported preferences. Fix a woman $w$ with true preference $P_w$. Her belief is a probability distribution over the profile $P_{-w}$ of all other agents' preferences; it is symmetric if it is invariant under every permutation of the names of the men, applied simultaneously to all preference lists. A truncation of $P_w$ is a list that ranks, in the order of $P_w$, the $t$ most preferred men acceptable under $P_w$, for some $t\geq0$, and declares all others unacceptable. A report $Q'$ weakly dominates $Q$ if, for every threshold outcome in $M\cup\{\text{single}\}$, the probability that $w$ receives an outcome at least as good as that threshold under her true preferences is at least as large under $Q'$ as under $Q$.

**Theorem (Roth and Rothblum 1999).** If $w$'s belief is symmetric, then for every ranking $Q$ that $w$ could report there is a truncation $T$ of $P_w$ that weakly dominates $Q$.

## Expansion

- Show that a list ranking two men in the opposite order to $P_w$ is weakly dominated by the list that swaps them, using symmetry of beliefs under exchanging those two men's names.
- Iterate to reduce any ranking to one consistent with the order of $P_w$ on the men it lists.
- Drop from the end of the order-consistent list the men who are unacceptable under $P_w$. An acceptable match stays the same. A match worse than being single is replaced by being single or by an acceptable match, since a further rejection can bring new proposals. So this weakly improves the outcome distribution, and the list is now at most as long as the list of acceptable men.
- Show that, among order-consistent lists of acceptable men, replacing a listed man by an omitted man whom $w$ prefers to him, with this length kept, weakly improves the outcome distribution, again by permutation symmetry. Repeating this leaves the truncation of the same length. Inserting an omitted man without removing another is not enough, since it can lower the probability of the best outcome.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. E. Roth and U. G. Rothblum, Truncation Strategies in Matching Markets: In Search of Advice for Participants, Econometrica 67(1) (1999) 21-43: [doi:10.1111/1468-0262.00002](https://doi.org/10.1111/1468-0262.00002).
