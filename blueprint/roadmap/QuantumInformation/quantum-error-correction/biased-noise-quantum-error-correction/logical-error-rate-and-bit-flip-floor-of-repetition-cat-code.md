# Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code

Under i.i.d. biased Pauli noise with $p_{ZY} = p_Z + p_Y \in (0, 1/2)$ and $p_{XY} = p_X + p_Y \in (0, 1/2)$, the odd-distance $d$ repetition-cat code achieves exponential phase-flip suppression $p_{L,Z}(d) \le (4 p_{ZY}(1 - p_{ZY}))^{d/2}$ but suffers an uncorrectable bit-flip floor $p_{L,X}(d) = \frac{1 - (1 - 2p_{XY})^d}{2} \le d p_{XY}$.

Let $d = 2t + 1 \ge 3$ be an odd integer, let $\mathcal{R}_d^Z$ be the phase-flip repetition code on $d$ physical qubits subject to independent biased Pauli noise $(p_X, p_Y, p_Z)$, and set the marginal phase-flip and bit-flip probabilities $p_{ZY} = p_Z + p_Y \in (0, 1/2)$ and $p_{XY} = p_X + p_Y \in (0, 1/2)$.

**(Theorem, Guillaud–Mirrahimi 2019; Guillaud–Mirrahimi 2021).**

**(1) Exact logical $Z$ failure probability and $50\%$ pure-dephasing threshold.** Under maximum-likelihood (majority-vote) decoding of the $X_j X_{j+1}$ syndromes, a logical $\bar{Z}$ error occurs if and only if at least $t + 1 = (d + 1)/2$ qubits experience a $Z$ or $Y$ error:

$$
p_{L,Z}(d) = \sum_{k = (d+1)/2}^{d} \binom{d}{k}\, p_{ZY}^k (1 - p_{ZY})^{d - k} \le \bigl(4 p_{ZY}(1 - p_{ZY})\bigr)^{d/2}.
$$

In particular, whenever $p_{ZY} < 1/2$, $4 p_{ZY}(1 - p_{ZY}) < 1$, so $p_{L,Z}(d) \to 0$ exponentially as $d \to \infty$ (exact $50\%$ code-capacity threshold for pure dephasing).

**(2) Exact logical $X$ bit-flip floor.** Because every single-qubit $X_j$ or $Y_j$ error flips $\bar{X}$ parity without triggering $X$-type checks, a logical $\bar{X}$ error occurs if and only if an odd number of qubits experience an $X$ or $Y$ error:

$$
p_{L,X}(d) = \sum_{\substack{1 \le k \le d \\ k \text{ odd}}} \binom{d}{k}\, p_{XY}^k (1 - p_{XY})^{d - k} = \frac{1 - (1 - 2 p_{XY})^d}{2} \le d\, p_{XY}.
$$

Consequently, for any fixed $p_{XY} > 0$, increasing $d$ monotonically *increases* $p_{L,X}(d)$ linearly at small $d p_{XY}$, imposing a bit-flip error floor $\ge p_{XY}$.

**(3) Optimal repetition distance and cat-qubit pairing.** Balancing $p_{L,Z}(d) \approx \binom{d}{(d+1)/2} p_{ZY}^{(d+1)/2}$ against $p_{L,X}(d) \approx d p_{XY}$ shows that the total logical error $p_{L,Z}(d) + p_{L,X}(d)$ is minimized at a finite optimal odd distance

$$
d^* = \Theta\!\left(\frac{\ln(1 / p_{XY})}{\ln\bigl(1 / (4 p_{ZY}(1 - p_{ZY}))\bigr)}\right),
$$

with minimum total logical error $\Theta(d^* p_{XY})$. For stabilized bosonic cat qubits with $p_{XY} = O(e^{-2|\alpha|^2})$, provided the hardware parameters keep $p_{ZY} = O(|\alpha|^2 \kappa_1 T)$ bounded strictly below $1/2$ (say $p_{ZY} \le p_{\max} < 1/2$) at the chosen photon number $|\alpha|^2 = \Theta(\log(1/\varepsilon))$, the bit-flip floor drops below target $\varepsilon > 0$ using only $d^* = O(\log(1/\varepsilon))$ physical modes per logical qubit.

## Proof sketch

For (1), since $p_{ZY} < 1/2$, $p_{ZY}/(1 - p_{ZY}) < 1$, so for every $k \ge d/2$ we have $p_{ZY}^k (1 - p_{ZY})^{d - k} \le \bigl(p_{ZY}(1 - p_{ZY})\bigr)^{d/2}$; summing $\binom{d}{k}$ over $k \ge (d+1)/2$ gives $2^{d - 1}$ and hence $p_{L,Z}(d) \le \frac{1}{2}(4 p_{ZY}(1 - p_{ZY}))^{d/2} \le (4 p_{ZY}(1 - p_{ZY}))^{d/2}$. For (2), subtracting the binomial expansion of $(1 - 2p_{XY})^d = ((1 - p_{XY}) - p_{XY})^d$ from $1 = ((1 - p_{XY}) + p_{XY})^d$ isolates twice the sum over odd $k$; Bernoulli's inequality $(1 - 2 p_{XY})^d \ge 1 - 2 d p_{XY}$ for $2 p_{XY} \in [0, 1]$ yields $\frac{1 - (1 - 2 p_{XY})^d}{2} \le d p_{XY}$.

## Depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Phase-flip repetition code under biased Pauli noise](phase-flip-repetition-code-under-biased-noise.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section IV. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section II. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
