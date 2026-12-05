# Prefix and completed-string weights

Reaching the prefix *birds watch* and producing exactly the sentence *birds watch* are different events. The second requires one more prediction: a stop symbol.

Fix a finite nonempty token alphabet $V$ and a distinguished symbol $e\notin V$. For each finite prefix $u\in V^*$, let $q(\cdot\mid u)$ be a probability distribution on $V\cup\{e\}$: its values are nonnegative and sum to one. Define the **completed-string weight** $p:V^*\to[0,1]$ by

$$
p(w)=r(w)q(e\mid w),\qquad r(\varepsilon)=1,\qquad r(ua)=r(u)q(a\mid u)\quad(a\in V).
$$

Here $\varepsilon$ is the empty prefix, $ua$ appends one token, and $r(w)$ is the probability of producing the tokens of $w$ without having stopped. Thus $p(\varepsilon)=q(e\mid\varepsilon)$. The rows of $q$ are supplied even at unreachable prefixes: the recursion never conditions by dividing by a zero prefix probability.

## A contrast

If $r(\text{birds watch})=1/8$ and $q(e\mid\text{birds watch})=1/2$, then $p(\text{birds watch})=1/16$. No fixed-length window should be charged that final factor unless it includes a stop prediction. The whole prefix can influence the next row; a bigram or an HMM is not assumed. Local row normalization alone does not assert that the completed weights sum to one.

## Depends on

None beyond finite words and finite probability distributions.

## Proof depends on

None (definition).

## Sources

- L. Du et al., [*A Measure-Theoretic Characterization of Tight Language Models*, §2, Definition 2.1 and the displayed formula immediately following it](https://aclanthology.org/2023.acl-long.543.pdf): autoregressive conditionals, the product along a prefix and the final EOS factor.
- M. Collins, [*Language Modeling*, §§1.2.1–1.2.2](https://www.cs.columbia.edu/~mcollins/lm-spring2013.pdf): fixed length versus variable length with a predicted stop symbol.
