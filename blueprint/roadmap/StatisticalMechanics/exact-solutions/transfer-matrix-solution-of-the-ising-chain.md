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

- [Ising Hamiltonian on a finite graph](../spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/hamiltonian.md): for $N \ge 3$ and $J \neq 0$, $H_N = J\,H$ with $H$ that unit-coupling Hamiltonian on the cycle graph of length $N$ in field $h/J$; for $J = 1$ the two coincide
- [Ising partition function](../spin-models/ising-model-on-a-finite-graph/the-finite-volume-ising-gibbs-measure/ising-z.md): for $N \ge 3$ and $J \neq 0$, $Z_N(\beta, J, h)$ is that partition function on the cycle graph of length $N$ with $\beta$ replaced by $\beta J$ and the field by $h/J$, since $\beta H_N = (\beta J)\,H$ with $H$ the unit-coupling Hamiltonian in field $h/J$

## Proof depends on

None.

## Expansion

Part 1: $e^{-\beta H_N(\sigma)} = \prod_i T_{\sigma_i \sigma_{i+1}}$, and summing over $\sigma$ gives the trace. The trace of $T$ is $2 e^{\beta J}\cosh(\beta h)$ and its determinant $e^{2\beta J} - e^{-2\beta J}$, which give $\lambda_\pm$; $\lambda_+ - |\lambda_-| \ge 2\min(e^{\beta J}\cosh\beta h, \sqrt{\cdot}) > 0$. Part 2: $\ln Z_N = N \ln\lambda_+ + \ln(1 + (\lambda_-/\lambda_+)^N)$, and $\lambda_+$ is analytic since the square root has a positive argument. Part 3 differentiates $\ln\lambda_+$. Part 4: at $h = 0$ the eigenvectors of $T$ are $(1, \pm 1)/\sqrt2$, which $\operatorname{diag}(1, -1)$ exchanges, so $\operatorname{tr}(\sigma^z T^r \sigma^z T^{N-r}) = \lambda_+^{N-r}\lambda_-^r + \lambda_+^r\lambda_-^{N-r}$ with $\lambda_+ = 2\cosh\beta J$ and $\lambda_- = 2\sinh\beta J$. The trace formula for the correlation holds at every finite $N$ (Peskin, Eqs. (32)–(33)), and with the zero-field eigenvalues and eigenvectors of his Eqs. (24)–(25) and the action of $\sigma^z$ in his Eq. (34) it gives the finite-$N$ expression; Peskin's Eqs. (35)–(38) are its limit $N \to \infty$. The finite-volume step is a lemma on traces of $2 \times 2$ matrices, and the limit a lemma on $\ln(1 + x^N)$ with $|x| < 1$. Contrast [the Curie–Weiss magnet](../spin-models/curie-weiss-mean-field-magnet.md), which orders at low temperature. At $h = 0$ and $N \ge 3$, part 1 also follows from the [high-temperature expansion](kramers-wannier-duality/ising-z-high-temp-expansion.md) of the graph's statistical mechanics: the cycle graph has exactly two even edge sets, the empty set and the whole cycle, giving $Z_N = 2^N\cosh^N(\beta J)(1 + \tanh^N(\beta J))$; the field $h \neq 0$, the limit and the magnetization need the transfer matrix.

## Sources

- M. E. Peskin, "Solution of the 1-Dimensional Ising Model", Physics 212 (Statistical Mechanics) lecture notes, Stanford University, Eqs. (10)–(12) (transfer matrix and $Z_N = \operatorname{tr} T^N$ for the periodic chain), (20)–(26) (eigenvalues, the limit and the free energy; zero-field eigenvalues $2\cosh\beta J$, $2\sinh\beta J$) and (32)–(38) (correlations and correlation length). [notes](https://www.slac.stanford.edu/~mpeskin/Physics212/Ising1d.pdf)
- K. K. Likharev, *Essential Graduate Physics: Statistical Mechanics*, Sec. 4.5, "Ising model: exact and numerical results" (in units with $k_B = 1$): the ring energy, the transfer matrix in a field, $Z = \operatorname{Tr} M^N = \lambda_+^N + \lambda_-^N$, the eigenvalues $\lambda_\pm$ given above, the free energy per spin and the magnetization $\eta = \sinh(h/T)/(\sinh^2(h/T) + e^{-4J/T})^{1/2}$. [LibreTexts edition](https://phys.libretexts.org/Bookshelves/Thermodynamics_and_Statistical_Mechanics/Essential_Graduate_Physics_-_Statistical_Mechanics_(Likharev)/04%3A_Phase_Transitions/4.05%3A_Ising_model_-_Exact_and_numerical_results)
- E. Ising, "Beitrag zur Theorie des Ferromagnetismus", *Zeitschrift für Physik* 31 (1925), 253–258. [doi:10.1007/BF02980577](https://doi.org/10.1007/BF02980577)
- H. A. Kramers and G. H. Wannier, "Statistics of the Two-Dimensional Ferromagnet. Part I", *Physical Review* 60 (1941), 252–262 (the transfer-matrix method). [doi:10.1103/PhysRev.60.252](https://doi.org/10.1103/PhysRev.60.252)
- L. Susskind, The Theoretical Minimum, Statistical Mechanics (Spring 2013), lecture 9, "The Ising model" (the one-dimensional chain and the absence of a transition). [lecture page](https://theoreticalminimum.com/courses/statistical-mechanics/2013/spring/lecture-9)
