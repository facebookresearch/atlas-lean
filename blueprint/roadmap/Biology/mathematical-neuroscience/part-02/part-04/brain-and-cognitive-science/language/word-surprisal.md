# Surprisal of a word in its context

The same word can be easy to predict after one prefix and unexpected after another. Prefix probabilities turn a model of whole sentences into a next-word score, without assuming that reading time is itself a probability.

**Setting.** Let $V$ be a countable vocabulary and let $\dashv \notin V$ be an end symbol.
A *probabilistic language model* is a probability distribution $P$ on the set of
finite strings $y = y_1 y_2 \cdots y_n \dashv$ with $n \ge 0$ and every $y_j \in V$.
For a string $u \in V^k$ write $\alpha(u)$ for the *prefix probability* of $u$, the
total probability of the strings whose first $k$ symbols are $u$. The empty string
has prefix probability $1$.

**Definition.** Fix a base $b > 1$ for logarithms. Let $u = w_1 \cdots w_k \in V^k$
with $\alpha(u) > 0$ and let $w \in V \cup \{\dashv\}$. The conditional probability of $w$
as the next symbol after $u$ is

$$
P(w \mid u) = \frac{\alpha(uw)}{\alpha(u)},
$$

where $\alpha(u\dashv)$ is the probability of the string $u\dashv$ itself. The *surprisal* of
$w$ in the context $u$ is

$$
s(w \mid u) = -\log_b P(w \mid u) \in [0, \infty],
$$

with the convention $-\log_b 0 = \infty$. With $b = 2$ surprisal is measured in bits.

## Basic properties

Since every string with prefix $u$ continues with exactly one symbol of
$V \cup \{\dashv\}$, countable additivity gives

$$
\sum_{w \in V \cup \{\dashv\}} P(w \mid u) = 1 .
$$

Hence $s(w \mid u) = 0$ exactly when $w$ is the only possible continuation, and
$s(w \mid u) = \infty$ exactly when $\alpha(uw) = 0$.

Surprisal is additive along a string. If $\alpha(w_1 \cdots w_n) > 0$, then the
product of the ratios $\alpha(w_1 \cdots w_i)/\alpha(w_1 \cdots w_{i-1})$ telescopes,
and because $\alpha$ of the empty string is $1$,

$$
\sum_{i=1}^{n} s(w_i \mid w_1 \cdots w_{i-1}) = -\log_b \alpha(w_1 \cdots w_n).
$$

## Worked case

Take $V = \{a, b, c\}$ and a model that puts probability $0.4$ on $a\,b\,\dashv$,
$0.2$ on $a\,c\,\dashv$ and $0.4$ on $c\,\dashv$. Then $\alpha(a) = 0.6$ and
$\alpha(a\,b) = 0.4$, so $P(b \mid a) = 2/3$ and $s(b \mid a) = \log_2 (3/2)$,
about $0.585$ bits. The first word has $s(a) = \log_2(1/0.6)$, about $0.737$
bits, and the sum $\log_2 (1/0.4)$, about $1.32$ bits, is the surprisal of the
prefix $a\,b$ as a whole.

## Model assumptions and empirical claims

The definition is a mathematical quantity of a given model $P$; it makes no claim
about people. Surprisal theory adds a linking hypothesis: the processing
difficulty of word $w_i$ is an increasing function of
$s(w_i \mid w_1 \cdots w_{i-1})$ computed from the comprehender's model, with
extra-sentential context held fixed. Hale (2001) proposed this measure as a model
of word-by-word cognitive load, and Levy (2008) states it as difficulty
proportional to surprisal. Whether reading times, brain responses or other
measures track surprisal, and for which model $P$, is an empirical question; Hale
(2016) reviews reported evidence from eye tracking, event-related potentials and
functional MRI.

## Depends on

- [Surprisal of an outcome](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/surprisal.md) for the bit convention.

## Proof depends on

None.

## Sources

- John Hale, "A Probabilistic Earley Parser as a Psycholinguistic Model",
  Proceedings of the Second Meeting of the North American Chapter of the
  Association for Computational Linguistics (NAACL 2001), ACL Anthology N01-1021,
  doi:10.3115/1073336.1073357. Section 1 ("Language models"): conditional
  next-word probabilities and the prefix probability as the total probability of
  derivations compatible with the prefix; Section 4 ("Linking hypothesis"): the
  log of the ratio of the previous prefix probability to the current one is the
  surprisal, proposed as word-by-word cognitive effort.
- Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3)
  (2008), 1126–1177, doi:10.1016/j.cognition.2007.05.006. Section 2, p. 1130,
  Eq. (2): difficulty proportional to the negative log probability of the word
  given the preceding words and context; the surrounding text notes that
  surprisal is zero for a forced word and grows without bound as the word becomes
  improbable.
- John Hale, "Information-theoretical complexity metrics", Language and
  Linguistics Compass 10(9) (2016), 397–412, doi:10.1111/lnc3.12196. Section 4.2:
  probability of an initial substring as the sum over derivations; Section 5.1:
  surprisal as the log reciprocal of the ratio of prefix probabilities;
  Section 5.2: review of empirical support.

- [Source text or publication record](https://doi.org/10.3115/1073336.1073357).
