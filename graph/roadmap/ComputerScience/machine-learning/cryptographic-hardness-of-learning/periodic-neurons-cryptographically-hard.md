# Cryptographic hardness of learning single periodic neurons

Song, Zadik and Bruna proved that learning a single periodic neuron under Gaussian inputs with small noise is as hard as worst-case lattice problems, via the continuous learning with errors problem, while the noiseless problem is solvable by lattice reduction.

**Theorem (Song–Zadik–Bruna, 2021).** For $\gamma > 1$ and a unit vector $w \in S^{d-1}$, the cosine neuron $f_{\gamma,w}(x) = \cos(2\pi\gamma\langle w, x \rangle)$ generates examples $(x, y)$ with $x \sim N(0, I_d)$ and $y = f_{\gamma,w}(x) + \xi$, where the noise $\xi$ is $\beta$-bounded and adversarial: $|\xi| \le \beta$, otherwise arbitrary. Since $f_{\gamma,w} = f_{\gamma,-w}$, the vector $w$ is identifiable at most up to sign. An algorithm weakly learns the class $\{f_{\gamma,w} : w \in S^{d-1}\}$ if for every $w$ it outputs, with probability at least $1 - \delta$ for a fixed constant $\delta \in (0, 1)$, a hypothesis whose squared loss is smaller than that of the best constant predictor by an inverse-polynomial edge. Then:

1. (Hardness) Let $\gamma = \gamma(d) \ge 2\sqrt d$ and $\tau = \tau(d) \in (0, 1)$ with $\gamma/\tau$ polynomially bounded in $d$, and let $\beta = \beta(d)$ satisfy $\beta/\tau = \omega(\sqrt{\log d})$. A polynomial-time algorithm that weakly learns the cosine neuron class under $\beta$-bounded adversarial noise yields a polynomial-time quantum algorithm for $O(d/\tau)$-approximate SVP (the reduction goes through continuous learning with errors with noise scale $\tau$, CLWE$_{\tau,\gamma}$). Under the conjecture that polynomial-factor approximate SVP has no polynomial-time quantum algorithm, no such learner exists.
2. (Recovery under exponentially small noise) If $1 \le \gamma \le d^Q$ for a fixed $Q > 0$ and $\beta \le \exp(-(d\log d)^3)$, then a lattice-reduction algorithm using $d + 1$ examples runs in $\mathrm{poly}(d)$ steps and, with probability $1 - \exp(-\Omega(d))$, outputs $w' \in S^{d-1}$ with $\min\{\|w' - w\|_2, \|w' + w\|_2\} = O(\beta/\gamma)$, which is approximate recovery up to sign; in particular, for $\gamma = \mathrm{poly}(d)$ with $\gamma = \omega(1)$ it weakly learns the class.

## Expansion

The hardness reduction starts from CLWE$_{\tau,\gamma}$: distinguishing samples $(x, z)$ with $x \sim N(0, I_d)$ and $z = \gamma\langle w, x \rangle + e \bmod 1$, $e$ Gaussian of scale $\tau$, from samples with $z$ uniform on $[-1/2, 1/2)$; Bruna, Regev, Song and Tang showed it is as hard as $O(d/\tau)$-approximate SVP for $\gamma \ge 2\sqrt d$ and $\gamma/\tau$ polynomial. Given a CLWE sample, the reduction forms the label $\cos(2\pi z)$. By periodicity and the Lipschitz property of the cosine, $\cos(2\pi z) = \cos(2\pi\gamma\langle w, x \rangle) + \tilde\xi$ with $|\tilde\xi| \le 2\pi|e|$, so the labels are those of the cosine neuron with *bounded adversarial* (not independent additive) noise, and the condition $\beta/\tau = \omega(\sqrt{\log d})$ ensures that with high probability all polynomially many noise values are within $\beta$. Under the null, the labels are independent of $x$, so no hypothesis beats the best constant; a weak learner therefore yields a distinguisher by testing its edge on fresh samples. For recovery, $\arccos$ applied to the labels gives values $\langle w, x_i \rangle$ up to an unknown sign and an unknown integer shift each; after finding a linear relation $\sum_i\lambda_ix_i = 0$ among the $d + 1$ inputs, the signs and shifts are found by integer relation detection with the LLL algorithm, which tolerates the exponentially small noise, and $w$ is then obtained, up to sign, by solving a linear system.

Key unstated prerequisites needed before this node is ready for formalization:

- Continuous learning with errors and its quantum worst-case hardness from approximate SVP.
- Weak learning relative to the best constant predictor, and the reduction from bounded adversarial label noise to CLWE noise via periodicity and Lipschitz continuity of the cosine.
- The LLL algorithm and integer relation detection with exponentially small error.

## Depends on

- [Continuous learning with errors (CLWE)](continuous-lwe.md)

## Proof depends on

- [Continuous learning with errors (CLWE)](continuous-lwe.md)
- [Quantum worst-case hardness of continuous LWE](hardness-of-continuous-lwe-from-lattice-problems.md)

## Sources

- M. J. Song, I. Zadik and J. Bruna, "On the cryptographic hardness of learning single periodic neurons", Advances in Neural Information Processing Systems 34 (2021), [proceedings.neurips.cc](https://proceedings.neurips.cc/paper_files/paper/2021/hash/f78688fb6a5507413ade54a230355acd-Abstract.html) (the hardness of weak learning under $\beta$-bounded adversarial noise, Theorem 3.3 and Corollary 3.4; the CLWE hardness, Theorem 2.2; recovery up to sign under exponentially small noise, Theorem 3.6 and Corollary 3.7).
