# Tardos's fingerprint code

Let $n$ and $c$ be positive integers and $0 < \varepsilon < 1$, and put $k = \lceil \log(1/\varepsilon) \rceil$, where $\log$ is the natural logarithm, $m = 100 c^2 k$, $t = 1/(300 c)$ and $Z = 20 c k$. *Tardos's fingerprint code* $F_{nc\varepsilon}$ is the following distribution over pairs $(X, \sigma)$ of an $n \times m$ matrix $X$ with entries in $\{0, 1\}$, row $j$ being the codeword of user $j$, and a rule $\sigma$ that maps each word $y \in \{0, 1\}^m$ to a set $\sigma(y) \subseteq [n]$ of accused users:

1. draw biases $p_1, \dots, p_m$ independently, each $p_i = \sin^2 r_i$ with $r_i$ uniform on $[t', \pi/2 - t']$, where $0 < t' < \pi/4$ and $\sin^2 t' = t$, so that every $p_i$ lies in $[t, 1 - t]$;
2. given the biases, draw the entries $X_{ji}$ independently, each equal to $1$ with probability $p_i$;
3. let $\sigma$ accuse user $j$ on the word $y$ when $\sum_{i \,:\, y_i = 1} U_{ji} > Z$, where $U_{ji}$ is the [Tardos weight](../differential-privacy/tardos-weight.md) of the bias $p_i$ and the bit $X_{ji}$; this sum is the [Tardos score](../differential-privacy/tardos-score.md) of user $j$ on $y$ for the biases $p$, and the rule is [Tardos accusation](../differential-privacy/tardos-accuses.md), with the score exceeding $Z$ strictly.

## Remarks

The source's claims beyond the statement above. The biases, and so the length, the weight of each bit and the threshold, depend only on $c$ and $\varepsilon$, not on $n$ (Section 2.2).

The rule $\sigma$ depends on the biases and on $X$: the code is a distribution over the pairs $(X, \sigma)$, a fingerprint code in the sense of Tardos's Definition 1.1.

## Depends on

- [Tardos weight](../differential-privacy/tardos-weight.md)
- [Tardos score](../differential-privacy/tardos-score.md)
- [Tardos accusation](../differential-privacy/tardos-accuses.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI [10.1145/1346330.1346335](https://doi.org/10.1145/1346330.1346335); author's copy <https://www.renyi.hu/~tardos/fingerprint.pdf>: Section 2.1 (the construction of $F_{nc\varepsilon}$, with the weights $U_{ji}$ and the threshold $Z = 20ck$), and Section 1.2, Definition 1.1 (fingerprint codes as distributions over pairs $(X, \sigma)$).
