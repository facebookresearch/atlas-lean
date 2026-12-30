# Tuning the Fixed-Share penalty to the number of switches

Let $N\ge 1$ and $T\ge 2$ be integers, let $k$ be an integer with $0<k<T-1$, and let $\eta>0$. For $N$ experts, $T$ rounds and $k$ switches, consider the penalty

$$
C(\alpha)=\frac{1}{\eta}\left((k+1)\ln N+k\ln\frac{1}{\alpha}
  +(T-1-k)\ln\frac{1}{1-\alpha}\right),\qquad 0<\alpha<1.
$$

It is minimized at $p=k/(T-1)$. With $H(p)=-p\ln p-(1-p)\ln(1-p)$ the binary entropy in nats, the minimum satisfies

$$
C(p)=\frac{(k+1)\ln N+(T-1)H(p)}{\eta}
\le \frac{(k+1)\ln N+k\ln((T-1)/k)+k}{\eta}.
$$

## Depends on

- [Entropy of two complementary probabilities](../../../../../../InformationTheory/entropy-and-mutual-information/binary-entropy/entropy-of-two-complementary-probabilities.md)
- [Real logarithm](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Gibbs' inequality](../../../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy-le-cross-entropy.md)

## Sources

- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, Appendix C, Corollary 11, (39)–(40) and the intervening minimization statement (PDF p. 20, interior choice of the share rate).
