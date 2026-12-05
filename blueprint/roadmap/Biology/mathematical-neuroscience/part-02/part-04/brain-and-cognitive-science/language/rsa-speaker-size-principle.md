# Size principle for the rational speech act speaker

In a reference game, a cooperative speaker can prefer a word that identifies fewer possible objects. Inverting the speaker model explains why a pragmatic listener may disagree with a literal listener.

**Setting.** A reference game consists of a finite nonempty set $R$ of referents
(the objects in context), a finite vocabulary $W$, and for each word $w \in W$ a
nonempty extension $[\![ w ]\!] \subseteq R$, the set of referents the word is
literally true of. Write $|w|$ for the number of elements of $[\![ w ]\!]$ and
$W_r = \{ w \in W : r \in [\![ w ]\!] \}$ for the words true of $r$; assume every
$W_r$ is nonempty. Let $P$ be a prior distribution on $R$ (the salience of each
referent).

The rational speech act model has three layers.

The *literal listener* hears $w$ and is uniform on its extension:

$$
L_0(r \mid w) = \frac{1}{|w|} \ \text{ if } r \in [\![ w ]\!],
\qquad L_0(r \mid w) = 0 \ \text{ otherwise}.
$$

The *speaker* with intended referent $r$ chooses among the words in $W_r$ with
probabilities proportional to $\exp\bigl(\lambda\, U(w; r)\bigr)$, where
$\lambda > 0$ is a rationality parameter, $c(w)$ is a cost, and

$$
U(w; r) = \log L_0(r \mid w) - c(w).
$$

The first term is the negative surprisal of $r$ under $L_0$. Words outside
$W_r$ get probability $0$.

The *pragmatic listener* inverts the speaker by Bayes' rule:

$$
L_1(r \mid w) = \frac{S_1(w \mid r)\, P(r)}{\sum_{r' \in R} S_1(w \mid r')\, P(r')} ,
$$

where $S_1$ is the speaker distribution; the pragmatic posterior is defined when the denominator is positive.

**Theorem.** Assume $\lambda = 1$ and that the cost $c$ is constant. Then for every
referent $r$ and every $w \in W_r$,

$$
S_1(w \mid r) = \frac{|w|^{-1}}{\sum_{w' \in W_r} |w'|^{-1}} .
$$

Consequently, writing $Z(r) = \sum_{w' \in W_r} |w'|^{-1}$, for every word $w$ whose
extension contains a referent of positive prior probability,

$$
L_1(r \mid w) = \frac{P(r) / Z(r)}{\sum_{r' \in [\![ w ]\!]} P(r') / Z(r')}
\ \text{ if } r \in [\![ w ]\!],
\qquad L_1(r \mid w) = 0 \ \text{ otherwise}.
$$

## Proof

For $w \in W_r$, $L_0(r \mid w) = 1/|w|$, so with $\lambda = 1$ and constant cost
$c_0$,

$$
\exp\bigl(U(w; r)\bigr) = \exp\bigl(\log |w|^{-1} - c_0\bigr) = e^{-c_0}\,|w|^{-1}.
$$

Normalizing over $W_r$ cancels the common factor $e^{-c_0}$, which gives the
formula for $S_1$. For the listener, $S_1(w \mid r') = 0$ when
$r' \notin [\![ w ]\!]$, and otherwise $S_1(w \mid r') = |w|^{-1} / Z(r')$. In the
ratio defining $L_1$ the factor $|w|^{-1}$ is common to the numerator and every
nonzero term of the denominator, so it cancels. The denominator is positive
because some $r' \in [\![ w ]\!]$ has $P(r') > 0$.

## Remarks

The speaker prefers a true word with a smaller extension, in inverse proportion to
the extension's size; this is the size principle. The same computation with a
general $\lambda > 0$ and constant cost gives $S_1(w \mid r)$ proportional to
$|w|^{-\lambda}$ on $W_r$. At equal prior salience the pragmatic listener then favors a referent with a smaller speaker normalizer, because a speaker meaning such a referent would more often
choose $w$.

In [concept generalization](../learning-and-memory/size-principle-likelihood-ratio.md), the uniform draw is an object from a candidate hypothesis. Here the literal listener is uniform over the referents of a word; the speaker then normalizes across the available true *words*.

## Worked case

Let $R$ contain a blue square $q$, a blue circle $o$ and a green square $g$, with a
uniform prior. The words are *blue* (true of $q, o$), *green* (true of $g$),
*square* (true of $q, g$) and *circle* (true of $o$). Then
$Z(q) = 1/2 + 1/2 = 1$ and $Z(o) = 1/2 + 1 = 3/2$. A speaker meaning $o$ says
*blue* with probability $(1/2)/(3/2) = 1/3$ and *circle* with probability $2/3$.
On hearing *blue*,

$$
L_1(q \mid \text{blue}) = \frac{1/1}{1/1 + 1/(3/2)} = \frac{3}{5},
\qquad L_1(o \mid \text{blue}) = \frac{2}{5},
$$

while the literal listener splits *blue* evenly between $q$ and $o$.

## Model assumptions and empirical claims

The theorem is a computation inside the model. That speakers choose words by this
soft-max rule with an informativeness utility, that listeners reason about such a
speaker, and that the prior is contextual salience are modeling assumptions. Frank
and Goodman (2012) tested the model with betting judgments in one-shot reference
games, measuring the prior separately in a salience condition; they report that
mean bets correlated with the model's predictions at $r = 0.98$ for speakers and
$r = 0.99$ for listeners. These are empirical findings about their stimuli and
participants, not consequences of the theorem.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael C. Frank and Noah D. Goodman, "Predicting Pragmatic Reasoning in
  Language Games", Science 336(6084) (2012), 998, doi:10.1126/science.1218633.
  Eq. (1): listener posterior over referents from the speaker likelihood and the
  prior; Eq. (2): speaker likelihood proportional to the inverse extension size,
  normalized over the words that apply to the intended referent; the text reports
  the salience measurement of the prior and the correlations $r = 0.98$ and
  $r = 0.99$.
- The same article's Supplementary Materials, Supplementary Text ("Model
  Derivation"): Eq. (S1), soft-max choice rule with decision noise parameter set to
  $1$; Eq. (S2), utility as informativeness minus a cost assumed constant;
  Eq. (S3), literal interpretation uniform on the objects a word is true of;
  Eq. (S4), the resulting speaker probability, which reduces to Eq. (2).
- Noah D. Goodman and Michael C. Frank, "Pragmatic language interpretation as
  probabilistic inference", Trends in Cognitive Sciences 20(11) (2016), 818–829,
  doi:10.1016/j.tics.2016.08.005. Section 2 ("A 'rational speech act' model"):
  the pragmatic listener by Bayes' rule, the speaker choosing in proportion to the
  exponential of a rationality parameter times utility, utility as the log
  probability of the intended world under the literal listener, and the literal
  listener conditioning the prior on the literal meaning.

- [Source text or publication record](https://doi.org/10.1126/science.1218633).
