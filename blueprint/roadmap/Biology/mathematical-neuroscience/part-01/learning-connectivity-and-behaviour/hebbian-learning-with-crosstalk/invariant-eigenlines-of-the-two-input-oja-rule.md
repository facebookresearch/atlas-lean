# Invariant eigenlines of the two-input Oja rule

The averaged two-input Oja rule with synaptic crosstalk is a planar flow driven by the matrix $\mathbf{EC}$. This page concerns the lines through the origin spanned by eigenvectors of $\mathbf{EC}$, and asks how the flow acts on them.

**Setting.** A neuron with two input channels learns weights $\mathbf w = (w_1, w_2)$ by the averaged Oja rule with synaptic crosstalk (inspecific Hebbian updates):

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the error (crosstalk) matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$ ($q = 1$ means no crosstalk), $v > 0$, negative input correlation $c < 0$, $v > |c|$, $v > |\delta|$ and $\det \mathbf C = v(v+\delta) - c^2 > 0$. The parameter $\delta$ measures input bias. An eigenline is a line through the origin spanned by an eigenvector of $\mathbf{EC}$.

**Lemma.** The eigenlines are invariant under the flow.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Lemma 2.2, <https://doi.org/10.48550/arXiv.1207.7257>.
