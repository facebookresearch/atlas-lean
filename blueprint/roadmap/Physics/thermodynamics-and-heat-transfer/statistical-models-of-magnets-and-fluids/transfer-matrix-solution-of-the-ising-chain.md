# Transfer-matrix solution of the Ising chain

The partition function of the periodic Ising chain of $N$ spins in a field is $\lambda_+^N + \lambda_-^N$, the trace of the $N$-th power of a $2 \times 2$ transfer matrix. Since $\lambda_+ > |\lambda_-|$, the free energy per spin is $-\beta^{-1}\ln\lambda_+$, real-analytic at every positive temperature, so the chain has no phase transition.

Let $N \ge 1$, $J, h \in \mathbb{R}$ and $\beta > 0$. For $\sigma = (\sigma_1, \dots, \sigma_N) \in \{-1, 1\}^N$ with the periodic convention $\sigma_{N+1} = \sigma_1$, let

$$
H_N(\sigma) = -J \sum_{i=1}^{N} \sigma_i \sigma_{i+1} - h \sum_{i=1}^{N} \sigma_i, \qquad Z_N = \sum_{\sigma} e^{-\beta H_N(\sigma)} .
$$

For $N = 1$ the bond term is $-J\sigma_1^2 = -J$, and for $N = 2$ the bond $\sigma_1\sigma_2$ is counted twice. Let $T$ be the symmetric matrix indexed by $\{1, -1\}$ with $T_{s s'} = \exp\big(\beta J s s' + \tfrac12 \beta h (s + s')\big)$, and

$$
\lambda_\pm = e^{\beta J} \cosh(\beta h) \pm \sqrt{e^{2\beta J} \sinh^2(\beta h) + e^{-2\beta J}} .
$$

1. $Z_N = \operatorname{tr} T^N = \lambda_+^N + \lambda_-^N$, and $\lambda_+ > |\lambda_-| \ge 0$.
2. The limit $f(\beta, h) = -\lim_{N \to \infty} (\beta N)^{-1} \ln Z_N$ exists and equals $-\beta^{-1} \ln \lambda_+$. It is real-analytic on $(0, \infty) \times \mathbb{R}$.
3. The magnetization per spin $m = -\partial f / \partial h$ is

$$
m(\beta, h) = \frac{\sinh(\beta h)}{\sqrt{\sinh^2(\beta h) + e^{-4\beta J}}} ,
$$

a continuous function of $h$ with $m(\beta, 0) = 0$ for every $\beta > 0$, for either sign of $J$: there is no spontaneous magnetization.

4. At $h = 0$, with $t = \tanh(\beta J)$, the spin correlations are $\langle \sigma_i \sigma_{i+r} \rangle_N = (t^r + t^{N-r}) / (1 + t^N)$ for $0 \le r \le N$, which tends to $t^r$ as $N \to \infty$; for $J \neq 0$ the correlation length is $-1/\ln|t|$, finite at every $\beta > 0$.

## Depends on

- [Ising Hamiltonian on a finite graph](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md): for $N \ge 3$ and $J = 1$, $H_N$ is that Hamiltonian on the cycle graph of length $N$
- [Ising partition function](../../../StatisticalMechanics/spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md): $Z_N$ is that partition function on the cycle graph, after scaling $\beta$ by $J > 0$

## Proof depends on

None.

## Expansion

Part 1: $e^{-\beta H_N(\sigma)} = \prod_i T_{\sigma_i \sigma_{i+1}}$, and summing over $\sigma$ gives the trace. The trace of $T$ is $2 e^{\beta J}\cosh(\beta h)$ and its determinant $e^{2\beta J} - e^{-2\beta J}$, which give $\lambda_\pm$; $\lambda_+ - |\lambda_-| \ge 2\min(e^{\beta J}\cosh\beta h, \sqrt{\cdot}) > 0$. Part 2: $\ln Z_N = N \ln\lambda_+ + \ln(1 + (\lambda_-/\lambda_+)^N)$, and $\lambda_+$ is analytic since the square root has a positive argument. Part 3 differentiates $\ln\lambda_+$. Part 4: at $h = 0$ the eigenvectors of $T$ are $(1, \pm 1)/\sqrt2$, which $\operatorname{diag}(1, -1)$ exchanges, so $\operatorname{tr}(\sigma^z T^r \sigma^z T^{N-r}) = \lambda_+^{N-r}\lambda_-^r + \lambda_+^r\lambda_-^{N-r}$ with $\lambda_+ = 2\cosh\beta J$ and $\lambda_- = 2\sinh\beta J$. The finite-volume step is a lemma on traces of $2 \times 2$ matrices, and the limit a lemma on $\ln(1 + x^N)$ with $|x| < 1$. Contrast [the Curie–Weiss magnet](curie-weiss-mean-field-magnet.md), which orders at low temperature. At $h = 0$ and $N \ge 3$, part 1 also follows from the [high-temperature expansion](../../../StatisticalMechanics/exact-solutions/kramers-wannier-duality/ising-z-high-temp-expansion.md) of the graph's statistical mechanics: the cycle graph has exactly two even edge sets, the empty set and the whole cycle, giving $Z_N = 2^N\cosh^N(\beta J)(1 + \tanh^N(\beta J))$; the field $h \neq 0$, the limit and the magnetization need the transfer matrix.

## Sources

- E. Ising, "Beitrag zur Theorie des Ferromagnetismus", *Zeitschrift für Physik* 31 (1925), 253–258. [doi:10.1007/BF02980577](https://doi.org/10.1007/BF02980577)
- H. A. Kramers and G. H. Wannier, "Statistics of the Two-Dimensional Ferromagnet. Part I", *Physical Review* 60 (1941), 252–262 (the transfer-matrix method). [doi:10.1103/PhysRev.60.252](https://doi.org/10.1103/PhysRev.60.252)
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2013), lecture 9, "The Ising model" (the one-dimensional chain and the absence of a transition). [lecture page](https://theoreticalminimum.com/courses/statistical-mechanics/2013/spring/lecture-9)
