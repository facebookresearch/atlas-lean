# Real eigenvalues of EC in the two-input Oja rule

Under synaptic crosstalk, the averaged two-input Oja rule is driven by the matrix $\mathbf{EC}$, the input covariance pre-multiplied by an error matrix. This page asks what the eigenvalues and eigendirections of $\mathbf{EC}$ are, and when its two eigenvalues are equal.

**Setting.** A neuron with two input channels learns weights $\mathbf w = (w_1, w_2)$ by the averaged Oja rule with synaptic crosstalk (inspecific Hebbian updates):

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the error (crosstalk) matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$ ($q = 1$ means no crosstalk), $v > 0$, negative input correlation $c < 0$, $v > |c|$, $v > |\delta|$ and $\det \mathbf C = v(v+\delta) - c^2 > 0$. The parameter $\delta$ measures input bias. Set $\beta = qc + (1-q)v$ and $q^* = v/(v - c) \in (1/2, 1)$, so $\beta = 0$ exactly when $q = q^*$. An eigenline is a line through the origin spanned by an eigenvector of $\mathbf{EC}$, and its slope is the ratio $w_2/w_1$ along it.

**Lemma.** $\mathbf{EC}$ has real eigenvalues
$$\mu_{1,2} = \tfrac12\Big(2(1-q)c + q(2v + \delta) \pm \sqrt{\Delta}\Big), \qquad \Delta = \big[2qc + (1-q)(2v+\delta)\big]^2 + (2q-1)\delta^2,$$
and, when $\beta \ne 0$, with eigenline slopes $z_{1,2} = (-q\delta \pm \sqrt\Delta)/(2\beta)$; they coincide exactly when $\delta = 0$ and $q = q^*$. When $\beta = 0$ and $\delta \ne 0$, the eigenlines are the vertical line $w_1 = 0$ and the line of slope $(1-q)/q$. When $\beta = 0$ and $\delta = 0$, $\mathbf{EC}$ is a multiple of the identity and every line through the origin is an eigenline.

## Proof sketch

The eigenvalues are the roots of $X^2 - \operatorname{tr}(\mathbf{EC})X + \det(\mathbf{EC})$ with $\det(\mathbf{EC}) = (2q-1)\det\mathbf C > 0$, and the discriminant is a sum of squares, hence real. The first row of $\mathbf{EC}$ is $\big(q(v+\delta) + (1-q)c,\ \beta\big)$, so an eigenvector $(1, z)$ for $\mu$ satisfies $\beta z = \mu - q(v+\delta) - (1-q)c$, which gives the slopes when $\beta \ne 0$. When $\beta = 0$, $\mathbf{EC}$ is lower triangular, so $(0,1)$ is an eigenvector, and the other eigenvector is $(q\delta, (1-q)\delta)$.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Lemma 2.1, <https://doi.org/10.48550/arXiv.1207.7257>.
