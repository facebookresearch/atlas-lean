# Stochastic threshold and single-shot decoding of quantum expander codes

Under local stochastic Pauli noise below a positive constant threshold $p_0 > 0$, small-set-flip decodes constant-rate quantum expander codes with logical failure probability decaying exponentially in $\sqrt{n}$—far above the adversarial weight bound—and remains robust to noisy syndrome measurements, achieving single-shot error correction.

Let $\{\mathcal{C}_n\}$ be a family of quantum expander codes built from $(d_V, d_C)$-regular two-sided $(\gamma, \delta)$-expander factor graphs with $\delta < 1/8$, blocklength $n$, constant rate $k/n = \Omega(1)$, and distance $d = \Theta(\sqrt{n})$.

**(1)** (Stochastic decoding threshold, Fawzi–Grospellier–Leverrier 2018, Theorems 8 and 12, with perfect syndromes) There exists a constant threshold $p_0 > 0$ (depending only on $\gamma, \delta, d_V, d_C$) such that under any local stochastic Pauli noise model with parameter $p < p_0$ (meaning $\Pr[S \subseteq E] \le p^{|S|}$ for every qubit subset $S$), small-set-flip decoding fails with probability at most

$$
P_{\mathrm{fail}} \le \exp\bigl(-\Omega(\sqrt{n})\bigr),
$$

even though typical random errors have linear weight $\Theta(n) \gg d = \Theta(\sqrt{n})$.

**(2)** (Single-shot robustness to syndrome noise, Theorem 13) If $\delta < 1/16$ and the syndrome bits suffer local stochastic measurement error with parameter $p_{\mathrm{synd}}$ below a constant threshold, then one round of the small-set-flip decoder with parameter $\beta < \beta_1$ outputs a correction $\hat{E}$ such that $E \oplus \hat{E}$ is equivalent, up to stabilizers, to an error that is local stochastic with parameter $K p_{\mathrm{synd}}^{1/c_0}$ for constants $K, c_0$, without $O(d)$ repeated rounds of syndrome extraction.

## Proof sketch

Decompose a random error $E$ into connected clusters in the check-adjacency graph of $\mathcal{C}_n$. A percolation / union-bound count over connected trees shows that for $p$ below $p_0$, with probability $1 - \exp(-\Omega(\sqrt{n}))$ every connected cluster of $E$ has size strictly below the adversarial small-set-flip radius $w_{\max} = \Omega(\sqrt{n})$, and Fawzi, Grospellier and Leverrier show via a percolation-chunk analysis on the syndrome-adjacency graph that small-set-flip confines and clears the random error without percolating across the distance threshold. With faulty syndromes, modifying the syndrome-weight Lyapunov function by $O(|D|)$ proves that residual errors remain confined to small clusters around syndrome faults, giving single-shot stability across repeated cycles.

## Depends on

- [Linear-time adversarial decoding guarantee for quantum expander codes](linear-time-adversarial-decoding-threshold-for-quantum-expander-codes.md)
- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)

## Proof depends on

- [Linear-time adversarial decoding guarantee for quantum expander codes](linear-time-adversarial-decoding-threshold-for-quantum-expander-codes.md)
- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)

## Sources

- O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance with quantum expander codes*, Proc. 59th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2018), 743–754, Theorems 1 and 2. <https://doi.org/10.1109/FOCS.2018.00076>
