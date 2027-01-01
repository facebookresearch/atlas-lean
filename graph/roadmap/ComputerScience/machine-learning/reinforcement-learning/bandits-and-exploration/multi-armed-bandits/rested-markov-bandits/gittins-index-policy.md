# Gittins index policy

Let a [rested Markov bandit](rested-markov-bandit.md) have arms $(S_i, P_i, r_i)$ for $i = 1, \dots, k$, let
$0 < \alpha < 1$, and for each arm $i$ let $g_i : S_i \to \mathbb{R}$ be the
[Gittins index](../../../../../heuristic-search-and-planning/markov-decision-processes/gittins-index.md) of the Markov arm
$(S_i, P_i, r_i)$ for the discount $\alpha$. For a joint state $y$, write

$$
M(y) = \Bigl\{a \in \{1, \dots, k\} : g_a\bigl(y(a)\bigr) = \max_{1 \le i \le k} g_i\bigl(y(i)\bigr)\Bigr\}
$$

for the arms whose current index is largest. Fix a joint state $x$. We say that a policy $\pi$ for the bandit is a
Gittins index policy from $x$ for the discount $\alpha$ when $\pi(M(x_t) \mid h_t) = 1$ for every $t \ge 0$ and
every history $h_t = (x_0, a_0, \dots, x_t)$ that has positive probability under the
[law of the histories](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)
of length $t$ of $\pi$ from $x_0 = x$. When $M(x_t)$ holds several arms, $\pi(\cdot \mid h_t)$ may split its mass
among them arbitrarily, and the split may depend on the whole history $h_t$.

## Remarks

The source's claims beyond the statement above. The source builds the policy on the index (35.8), the fair charge
(§35.4.1, p. 448; §35.4.2, p. 450), which
[equals the ratio form (35.9)](../../../../../heuristic-search-and-planning/markov-decision-processes/fair-charge-eq-gittins-index.md)
used here.

## Depends on

- [Rested Markov bandit](rested-markov-bandit.md)
- [Gittins index of a finite Markov arm](../../../../../heuristic-search-and-planning/markov-decision-processes/gittins-index.md)
- [History-dependent randomized policies and trajectory laws](../../../../../heuristic-search-and-planning/markov-decision-processes/history-dependent-policies/history-dependent-randomized-policies-and-trajectory-laws.md)

## Proof depends on

None.

## Sources

- T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020 (author copy), §35.4.2,
  p. 450: the definition of a Gittins index policy, and the tie-breaking that Theorem 35.9 allows. The source asks that
  the arm played in each round have the largest index; the page asks it after every history of positive probability.
  <https://tor-lattimore.com/downloads/book/book.pdf>
