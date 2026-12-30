# Tracking the best expert with fixed share

The Fixed-Share algorithm, which mixes a small fraction of weight uniformly after each exponential-weights update, competes with the best sequence of experts that switches a bounded number of times.

**Theorem (tracking the best expert).** Consider prediction with $N$ experts over $T$ rounds with a loss that is $\eta$-mixable (or exp-concave) with values in $[0, \infty)$. The Fixed-Share algorithm with parameter $\alpha \in (0, 1)$ keeps weights $v_{i,t}$, updates $\tilde v_{i,t} = v_{i,t} e^{-\eta \ell_{i,t}}$, and then shares

$$
v_{i,t+1} = (1 - \alpha) \frac{\tilde v_{i,t}}{\sum_j \tilde v_{j,t}} + \frac{\alpha}{N},
$$

predicting from the normalized weights by the aggregating rule. For every partition of $\{1, \dots, T\}$ into $k + 1$ consecutive segments and every assignment of one expert to each segment, with $L^{\mathrm{seg}}$ the total loss of that switching sequence, the cumulative loss of the algorithm satisfies

$$
L_T \le L^{\mathrm{seg}} + \frac{1}{\eta} \Bigl( (k + 1) \ln N + k \ln \frac{1}{\alpha} + (T - k - 1) \ln \frac{1}{1 - \alpha} \Bigr).
$$

For $T \ge 2$ and $0 < k < T - 1$, the choice $\alpha = k/(T - 1) \in (0, 1)$ gives at most $L^{\mathrm{seg}} + \frac1\eta \bigl( (k+1) \ln N + k \ln \frac{T-1}{k} + k \bigr)$. At the endpoints the formula is replaced by the corresponding boundary algorithms: for $k = 0$, exponential weights without sharing ($\alpha = 0$) gives $L_T \le L^{\mathrm{seg}} + \frac{\ln N}{\eta}$, and for $k = T - 1$, a switch at every round, the bound with any fixed $\alpha \in (0, 1)$ applies as stated.

## Depends on

- [No online algorithm competes with the best action sequence](../../../prediction-with-expert-advice/regret-in-the-experts-setting/dynamic-regret-lower-bound.md)
- [Mixability and the aggregating rule](aggregating-algorithm-for-mixable-losses.md)
- [Hedge weight update](../../../prediction-with-expert-advice/hedge-algorithm/update.md)
- [Total loss of an expert](../../../prediction-with-expert-advice/hedge-algorithm/expert-loss.md)

## Proof depends on

- [No online algorithm competes with the best action sequence](../../../prediction-with-expert-advice/regret-in-the-experts-setting/dynamic-regret-lower-bound.md)
- [The aggregating algorithm's loss bound with a nonuniform prior](aggregating-algorithm-prior-bound.md)
- [The Fixed-Share Markov prior on expert sequences](fixed-share-markov-prior.md)
- [Fixed-Share weights are marginals of exponential weights on sequences](fixed-share-sequence-weights.md)
- [Prior mass of an expert sequence under Fixed-Share](fixed-share-sequence-probability.md)
- [Tuning the Fixed-Share penalty to the number of switches](fixed-share-rate-tuning.md)
- [Vovk's aggregating algorithm achieves ln N regret for mixable losses](aggregating-algorithm-for-mixable-losses.md)

## Sources

- M. Herbster and M. K. Warmuth, *Tracking the best expert*, Machine Learning 32(2), 151-178, 1998, loss bounds of the Fixed-Share algorithm. <https://doi.org/10.1023/A:1007424614876>
- J. Mourtada and O.-A. Maillard, [*Efficient tracking of a growing number of experts*](https://proceedings.mlr.press/v76/mourtada17a.html), ALT 2017, PMLR 76, §2, Assumption 1 and footnote 1, §5.1, Lemma 4 and Proposition 5, and Appendix C, Corollary 11, (39)–(40) and proof (PDF pp. 4, 10–11, 19–21). Their exp-concave bound uses uniform initialization and counts changes of expert.
- W. M. Koolen and S. de Rooij, [*Universal Codes from Switching Strategies*](https://arxiv.org/abs/1311.6536v1), published in IEEE Transactions on Information Theory 59(11), 2013 (as the arXiv listing records, listing read 2026-12-23); read in arXiv:1311.6536v1, §IV-A, Figure 5 and Theorem 4 (pp. 6–7, sharing with possible reselection), §IV-B, Lemma 6 (p. 8, fixed switch decisions), and §V-D (p. 16, extension to mixable losses).
