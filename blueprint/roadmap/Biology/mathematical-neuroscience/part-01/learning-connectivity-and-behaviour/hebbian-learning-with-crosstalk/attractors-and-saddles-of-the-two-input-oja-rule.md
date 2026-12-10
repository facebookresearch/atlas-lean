# Attractors and saddles of the two-input Oja rule

The averaged two-input Oja rule with synaptic crosstalk is a planar flow driven by the matrix $\mathbf{EC}$. This page asks, when $\mathbf{EC}$ has two distinct eigenvalues, which weight vectors are equilibria of the rule and which of them attract.

**Setting.** A neuron with two input channels learns weights $\mathbf w = (w_1, w_2)$ by the averaged Oja rule with synaptic crosstalk (inspecific Hebbian updates):

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the error (crosstalk) matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$ ($q = 1$ means no crosstalk), $v > 0$, negative input correlation $c < 0$, $v > |c|$, $v > |\delta|$ and $\det \mathbf C = v(v+\delta) - c^2 > 0$. The parameter $\delta$ measures input bias. The eigenvalues of $\mathbf{EC}$ are real, and they are distinct unless $\delta = 0$ and $q = q^* = v/(v-c)$ ([Real eigenvalues of EC in the two-input Oja rule](real-eigenvalues-of-ec-in-the-two-input-oja-rule.md)).

**Proposition.** Suppose $\mathbf{EC}$ has distinct eigenvalues $\mu_1 > \mu_2$. The equilibria are the origin, which repels, and the two opposite pairs of eigenvectors of $\mathbf{EC}$ normalised by $\mathbf w^T\mathbf C\mathbf w = \mu$, where $\mu$ is the eigenvalue of the pair. The pair for the larger eigenvalue $\mu_1$ are hyperbolic attracting nodes; the pair for $\mu_2$ are saddles.

## Proof sketch

At an equilibrium $\mathbf{EC}\mathbf w = (\mathbf w^T\mathbf C\mathbf w)\mathbf w$, so $\mathbf w$ is an eigenvector of $\mathbf{EC}$ scaled so that $\mathbf w^T\mathbf C\mathbf w$ equals its eigenvalue. Linearisation at a normalised eigenvector shows two negative eigenvalues for the top direction and opposite signs for the other.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Section 2.1 (Description and stability of equilibria), <https://doi.org/10.48550/arXiv.1207.7257>.
