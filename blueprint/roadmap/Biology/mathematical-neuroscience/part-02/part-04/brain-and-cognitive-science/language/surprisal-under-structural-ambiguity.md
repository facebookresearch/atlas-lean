# Surprisal under structural ambiguity: prefix probabilities and the mixture over analyses

When a sentence prefix admits several parses, each analysis can predict a different next word. The overall prediction averages these alternatives before taking the logarithm.

**Setting.** Use logarithms to a fixed base $b>1$, with $-\log_b 0=+\infty$. Let $\mathcal{T}$ be a countable set of complete structures with a
probability distribution $P$, where each structure $T$ determines a finite string
$y(T)$ over a vocabulary $V$ followed by an end symbol $\dashv \notin V$. For
$u \in V^k$ let $\mathcal{T}_u$ be the set of structures whose string begins with
$u$, and let $\alpha(u) = P(\mathcal{T}_u)$ be the prefix probability of $u$. For a
probabilistic context-free grammar, $\mathcal{T}$ is the set of complete
derivations and $\alpha(u)$ is the total probability of the derivations whose
yield begins with $u$.

Fix $u$ with $\alpha(u) > 0$ and a partition of $\mathcal{T}_u$ into countably
many *analyses* $A_1, A_2, \ldots$ with $P(A_j) > 0$ for every $j$ (for example,
the classes of derivations that share a partial parse of $u$). Write

$$
\pi_j = \frac{P(A_j)}{\alpha(u)}, \qquad
q_j(w) = \frac{P(A_j \cap \mathcal{T}_{uw})}{P(A_j)}
$$

for the probability of analysis $j$ given $u$ and the probability that analysis
$j$ continues with the word $w$.

**Theorem.** For every $w \in V$:

1. (prefix-probability form) the conditional probability of $w$ after $u$ is
    $P(w \mid u) = \alpha(uw)/\alpha(u)$, so

    $$
    s(w \mid u) = \log_b \alpha(u) - \log_b \alpha(uw);
    $$

2. (mixture over analyses) the conditional probability is the
    $\pi$-weighted average of the per-analysis predictions,

    $$
    P(w \mid u) = \sum_j \pi_j \, q_j(w),
    \qquad
    s(w \mid u) = -\log_b \sum_j \pi_j \, q_j(w);
    $$

3. (update of the analyses) if $P(w \mid u) > 0$, the probability of
    analysis $j$ given $uw$ is

    $$
    \frac{P(A_j \cap \mathcal{T}_{uw})}{\alpha(uw)}
    = \frac{\pi_j \, q_j(w)}{\sum_l \pi_l \, q_l(w)} .
    $$

## Proof

Part 1 is the definition of conditional probability for the string-valued random
variable $y(T)$: the event that the string begins with $uw$ is $\mathcal{T}_{uw}$,
and it is contained in $\mathcal{T}_u$. Taking $-\log_b$ gives the surprisal.

For part 2, the sets $A_j \cap \mathcal{T}_{uw}$ partition $\mathcal{T}_{uw}$
because the $A_j$ partition $\mathcal{T}_u \supseteq \mathcal{T}_{uw}$. By countable
additivity,

$$
\frac{\alpha(uw)}{\alpha(u)} = \sum_j \frac{P(A_j)}{\alpha(u)}
\cdot \frac{P(A_j \cap \mathcal{T}_{uw})}{P(A_j)} = \sum_j \pi_j \, q_j(w) .
$$

For part 3, write $P(A_j \cap \mathcal{T}_{uw}) = \alpha(u)\,\pi_j\,q_j(w)$ and divide
by $\alpha(uw) = \alpha(u) \sum_l \pi_l\, q_l(w)$.

## Worked case

The prefix *the horse raced past the barn* has two analyses: $A_1$, in which
*raced* is the main verb, and $A_2$, in which *raced past the barn* is a reduced
relative clause modifying *the horse*. Take a grammar in which a second finite verb
cannot continue the main-verb analysis, so $q_1(\text{fell}) = 0$. With the
illustrative values $\pi_1 = 0.9$, $\pi_2 = 0.1$ and $q_2(\text{fell}) = 0.2$
(chosen for the example, not estimated from data),

$$
P(\text{fell} \mid u) = 0.9 \cdot 0 + 0.1 \cdot 0.2 = 0.02 ,
$$

so $s(\text{fell} \mid u) = \log_2 50$, about $5.64$ bits, and by part 3 the
reduced-relative analysis receives probability $1$ after *fell*. If instead the two
analyses were equally probable, $P(\text{fell} \mid u) = 0.1$ and the surprisal
would be $\log_2 10$, about $3.32$ bits. A word that only a disfavored analysis
predicts is surprising because the prior weight on the favored analysis is lost.
The same number equals the relative entropy of the update over complete structures,
by [Surprisal equals the relative entropy of the update over complete
structures](surprisal-equals-relative-entropy-of-structure-update.md).

## Model assumptions and empirical claims

The theorem holds for any such model. In Hale's (2001) account of garden-path
sentences the comprehender computes all analyses in parallel, and the difficulty at
the disambiguating word comes from the drop in the total probability of the
surviving analyses, not from reanalysis. Treating the comprehender's grammar as a
probabilistic grammar, the probabilities as estimated from corpus frequencies, and
difficulty as surprisal are modeling assumptions; whether they predict garden-path
effects in human reading is an empirical claim about a particular grammar.

## Expansion

Statement prerequisites:

- [Surprisal of a word in its context](word-surprisal.md)

Proof prerequisites:

- [Surprisal of a word in its context](word-surprisal.md)

## Sources

- John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model",
  Proceedings of the Second Meeting of the North American Chapter of the
  Association for Computational Linguistics (NAACL 2001), ACL Anthology N01-1021,
  doi:10.3115/1073336.1073357. Section 1 ("Language models"): a probabilistic
  context-free grammar gives a sentence the total probability of its derivations,
  and the prefix probability is the sum of the probabilities of all derivations
  whose yield is compatible with the string seen so far; Section 3
  ("Parallelism"): the parser keeps all parses, and garden-pathing is explained by
  the reduction in probability of the new tree set; Section 4 ("Linking
  hypothesis"): the ratio of prefix probabilities, and its log as surprisal;
  Section 6.1: the garden-path sentence *the horse raced past the barn fell* with
  its main-verb and reduced-relative readings.
- Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3)
  (2008), 1126–1177, doi:10.1016/j.cognition.2007.05.006. Section 2.1, p. 1130:
  the probability of a prefix as the sum of the probabilities of the complete
  structures with that prefix, and the conditional distribution over structures
  given the prefix, Eq. (3).
- John Hale, "Information-theoretical complexity metrics", Language and
  Linguistics Compass 10(9) (2016), 397–412, doi:10.1111/lnc3.12196. Section 4.2:
  derivations as values of a random variable, and conditioning on an initial
  substring as selecting the derivations of that substring; Section 5.1: the
  transition probability of the next word as the ratio of prefix probabilities.

- [Source text or publication record](https://doi.org/10.1016/j.cognition.2007.05.006).
