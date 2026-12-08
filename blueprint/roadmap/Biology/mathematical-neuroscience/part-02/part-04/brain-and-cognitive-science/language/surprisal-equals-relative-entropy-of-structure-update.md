# Surprisal equals the relative entropy of the update over complete structures

When each complete syntactic structure determines its words, observing the next word rules out incompatible structures. The information gained about the structure is exactly the surprisal of that word at that prefix.

**Setting.** Use logarithms to a fixed base `$b>1$`, with `$-\log_b 0=+\infty$`. Let `$\mathcal{T}$` be a countable set of _complete structures_ (for
example, a sentence together with its syntactic analysis), equipped with a sigma-algebra in which every singleton, and hence every subset, is measurable, and let `$P$` be a
probability distribution on `$\mathcal{T}$`. Each `$T \in \mathcal{T}$` determines a
finite string `$y(T)$` over a vocabulary `$V$` followed by an end symbol
`$\dashv \notin V$`. Distinct structures may have the same string; that is how
ambiguity enters. For a string `$u \in V^k$` let `$\mathcal{T}_u$` be the set of
structures whose string begins with `$u$`, and let `$\alpha(u) = P(\mathcal{T}_u)$`.
The distribution of the string `$y(T)$` under `$P$` is a probabilistic language
model, so the surprisal `$s(w \mid u)$` of a next word is defined for it.

For `$u$` with `$\alpha(u) > 0$`, the _distribution over complete structures after
the prefix_ `$u$` is the conditional distribution

$$
P_u(T) = \frac{P(T)}{\alpha(u)} \ \text{ if } T \in \mathcal{T}_u,
\qquad P_u(T) = 0 \ \text{ otherwise}.
$$

We regard these conditional distributions as probability measures. For distributions `$q, p$` on `$\mathcal{T}$` the relative entropy of `$q$` with
respect to `$p$` is

$$
D(q \,\|\, p) = \sum_{T :\, q(T) > 0} q(T) \log_b \frac{q(T)}{p(T)},
$$

with the value `$\infty$` if `$p(T) = 0 < q(T)$` for some `$T$`. Equivalently, this is natural-log relative entropy divided by `$\ln b$`.

**Theorem.** Let `$u \in V^k$` and `$w \in V$` with `$\alpha(uw) > 0$`. Then

$$
D(P_{uw} \,\|\, P_u) = s(w \mid u) = -\log_b \frac{\alpha(uw)}{\alpha(u)} .
$$

Both equalities are interpreted in `$[0,+\infty]$`, with the nonnegative real logarithmic value embedded in that domain.

## Proof

Since $\mathcal{T}_{uw} \subseteq \mathcal{T}_u$, we have $\alpha(u) \ge \alpha(uw) > 0$,
so both conditional distributions are defined, and $P_{uw}(T) > 0$ exactly for
$T \in \mathcal{T}_{uw}$ with $P(T) > 0$. For every such $T$,

$$
\frac{P_{uw}(T)}{P_u(T)} = \frac{P(T)/\alpha(uw)}{P(T)/\alpha(u)}
= \frac{\alpha(u)}{\alpha(uw)} ,
$$

which does not depend on $T$. Therefore

$$
D(P_{uw} \,\|\, P_u) = \log_b \frac{\alpha(u)}{\alpha(uw)}
\sum_{T \in \mathcal{T}_{uw}} P_{uw}(T) = \log_b \frac{\alpha(u)}{\alpha(uw)} ,
$$

because $P_{uw}$ sums to $1$. The right side is $s(w \mid u)$.

## Remarks

The identity uses that each structure fixes its whole string, so conditioning on
the next word only removes structures and rescales the rest by one common factor.
It also assumes that the extra-sentential context is the same before and after
the word.

The direction matters. If the word rules out some structure $T$ with
$P_u(T) > 0$, then $P_{uw}(T) = 0$ and the reverse divergence
$D(P_u \,\|\, P_{uw})$ is infinite.

The theorem concerns surprisal only. It does not identify surprisal with the
change in the entropy of the distribution over structures, which is a different
quantity.

## Worked case

Let $\mathcal{T}$ have four structures with strings and probabilities
$T_1 : a\,b\,{\dashv}$ ($0.3$), $T_2 : a\,b\,{\dashv}$ ($0.1$, a second analysis
of the same string), $T_3 : a\,c\,{\dashv}$ ($0.2$) and $T_4 : c\,{\dashv}$
($0.4$). After the prefix $a$, $P_a = (0.5,\ 1/6,\ 1/3,\ 0)$; after $a\,b$,
$P_{ab} = (0.75,\ 0.25,\ 0,\ 0)$. Each surviving structure has its probability
multiplied by $1.5$, so

$$
D(P_{ab} \,\|\, P_a) = 0.75 \log_2 1.5 + 0.25 \log_2 1.5 = \log_2 1.5 ,
$$

about $0.585$ bits, which equals $-\log_2 \bigl(\alpha(a\,b)/\alpha(a)\bigr)$
with $\alpha(a) = 0.6$ and $\alpha(a\,b) = 0.4$.

## Model assumptions and empirical claims

The theorem is a fact about conditional distributions. Levy (2008) uses it to
argue that a resource-allocation theory, in which processing difficulty is the
size of the update of a fully parallel comprehender's distribution over
interpretations, predicts exactly the same word-by-word difficulty as surprisal.
That difficulty is measured by this relative entropy, and that people maintain
such a distribution, are modeling assumptions; whether difficulty tracks
surprisal is an empirical question that the theorem does not settle.

## Expansion

Statement prerequisites:

- [Surprisal of a word in its context](word-surprisal.md)

Proof prerequisites:

- [Surprisal of a word in its context](word-surprisal.md)

## Sources

- Roger Levy, "Expectation-based syntactic comprehension", Cognition 106(3)
  (2008), 1126–1177, doi:10.1016/j.cognition.2007.05.006. Section 2, p. 1130,
  Eq. (1): relative entropy of one distribution over structures with respect to
  another; Section 2.1 ("Proof of equivalence to surprisal"), pp. 1130–1131:
  setup of complete structures with surface strings, Eq. (3) defining the
  conditional distribution given the prefix, the statement Eq. (4), and the proof
  Eqs. (5)–(14), including the closing remark that the equivalence needs the
  extra-sentential context to stay fixed; Section 2.2, p. 1132: interpretation as
  the update of a parallel parser's distribution over complete parses; footnote 2,
  p. 1128: surprisal is distinct from the entropy-reduction measure.

- [Source text or publication record](https://doi.org/10.1016/j.cognition.2007.05.006).
