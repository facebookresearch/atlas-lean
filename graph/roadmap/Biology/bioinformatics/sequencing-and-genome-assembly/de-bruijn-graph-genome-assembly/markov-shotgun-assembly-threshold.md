# Repeat-limited versus coverage-limited threshold for Markov shotgun assembly

Use the [circular read-sampling setup](iid-circular-shotgun-sampling-model.md) with a [stationary ergodic order-one Markov DNA source](markov-renyi-entropy-rate-order-two.md) of transition matrix $Q$. Fix $0<\varepsilon<1/2$ and $\bar L=L/\log G>0$, where $\log$ denotes the natural logarithm. Define $N_{\min}$, $N_{\mathrm{cov}}$ and $c_{\min}(\bar L)$ by the [perfect-reconstruction criterion and normalized coverage depth](minimum-normalized-coverage-depth.md), with probability taken under this Markov DNA model and the read-sampling model.

Let $H_2(Q)$ be the [order-two Rényi entropy rate](markov-renyi-entropy-rate-order-two.md). If $H_2(Q)>0$, then

$$
c_{\min}(\bar L)=
\begin{cases}
\infty,&\bar L<2/H_2(Q),\\
1,&\bar L>2/H_2(Q).
\end{cases}
$$

## Depends on

- [I.i.d. circular shotgun sampling model](iid-circular-shotgun-sampling-model.md)
- [Minimum normalized coverage depth for perfect reconstruction](minimum-normalized-coverage-depth.md)
- [Rényi entropy rate of order two for a Markov DNA source](markov-renyi-entropy-rate-order-two.md)

## Proof depends on

None.

## Expansion

- Prove that if $\bar L < 2/H_2(Q)$, a stationary ergodic order-one Markov DNA sequence of length $G$ contains a pair of interleaved repeats of length $L = \bar L\log G$ with probability $1 - o(1)$ as $G \to \infty$ (Motahari, Bresler and Tse 2013, arXiv:1203.6233, Section 3.2 and Appendix B.1, Lemma 7, p. 21).
- Prove that for a stationary ergodic order-one Markov DNA source with transition matrix $Q$ and $H_2(Q) > 0$, the expected number of length-$L$ repeats with $\bar{L} = L / \log G > 2 / H_2(Q)$ is $O(G^{2 - \bar{L} H_2(Q)} \log G) \to 0$ as $G \to \infty$ (Motahari, Bresler, and Tse 2013, arXiv:1203.6233, Appendix B.2).
- Prove that when no length-$L$ repeats occur and every position of the circular genome is covered by at least one read, the greedy overlap-assembly algorithm reconstructs the circular sequence uniquely (Motahari, Bresler, and Tse 2013, arXiv:1203.6233, Section 3 and Appendix B.2).

## Sources

- A. S. Motahari, G. Bresler and D. N. C. Tse, *Information theory of DNA shotgun sequencing*, IEEE Transactions on Information Theory 59 (2013), 6273–6289. <https://doi.org/10.1109/TIT.2013.2270273>
- Open copy: arXiv:1203.6233, Section 3.1, Theorem 6. <https://arxiv.org/abs/1203.6233>
