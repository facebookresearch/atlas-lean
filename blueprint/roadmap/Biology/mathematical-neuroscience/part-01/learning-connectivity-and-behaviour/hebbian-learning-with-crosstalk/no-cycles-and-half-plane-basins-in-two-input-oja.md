# No cycles and half-plane basins in two-input Oja

The averaged two-input Oja rule with synaptic crosstalk is a planar flow. This page asks about its global behaviour when the driving matrix $\mathbf{EC}$ has distinct eigenvalues: whether trajectories can cycle, and which initial weights end at which attractor.

**Setting.** A neuron with two input channels learns weights $\mathbf w = (w_1, w_2)$ by the averaged Oja rule with synaptic crosstalk (inspecific Hebbian updates):

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the error (crosstalk) matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$ ($q = 1$ means no crosstalk), $v > 0$, negative input correlation $c < 0$, $v > |c|$, $v > |\delta|$ and $\det \mathbf C = v(v+\delta) - c^2 > 0$. The parameter $\delta$ measures input bias. The eigenvalues $\mu_1 > \mu_2$ of $\mathbf{EC}$ are real and distinct when $\delta \ne 0$ or $q \ne q^* = v/(v-c)$. Then the nonzero equilibria are the eigenvectors $\mathbf w$ of $\mathbf{EC}$ scaled so that $\mathbf w^T\mathbf C\mathbf w$ equals their eigenvalue. The two attractors are the opposite pair for $\mu_1$, and the pair for $\mu_2$ are saddles ([Attractors and saddles of the two-input Oja rule](attractors-and-saddles-of-the-two-input-oja-rule.md)). The basin of an attractor is the set of initial weights whose trajectories converge to it.

**Theorem.** Suppose $\mathbf{EC}$ has distinct eigenvalues. The phase plane has no cycles, and the two attractors have open half-planes as basins.

## Proof sketch

The eigenlines of $\mathbf{EC}$ are invariant under the flow ([Invariant eigenlines of the two-input Oja rule](invariant-eigenlines-of-the-two-input-oja-rule.md)) and carry all the equilibria. A planar system whose invariant lines carry all the equilibria has no periodic orbits.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Corollary 2.6, <https://doi.org/10.48550/arXiv.1207.7257>.
