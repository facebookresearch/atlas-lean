# Crosstalk bifurcation in the unbiased Oja rule

Crosstalk mixes the Hebbian updates of the two inputs of an Oja neuron. This page asks how the phase plane of the averaged two-input Oja rule changes as the update quality $q$ varies, when the two inputs are unbiased and negatively correlated.

**Setting.** A neuron with two input channels learns weights $\mathbf w = (w_1, w_2)$ by the averaged Oja rule with synaptic crosstalk (inspecific Hebbian updates):

$$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^{T}\mathbf C\,\mathbf w)\,\mathbf w,$$

where the input covariance and the error (crosstalk) matrix are

$$\mathbf C = \begin{pmatrix} v + \delta & c \\ c & v \end{pmatrix}, \qquad \mathbf E = \begin{pmatrix} q & 1-q \\ 1-q & q \end{pmatrix},$$

with update quality $q \in (1/2, 1]$ ($q = 1$ means no crosstalk), $v > 0$, negative input correlation $c < 0$, $v > |c|$, $v > |\delta|$ and $\det \mathbf C = v(v+\delta) - c^2 > 0$. The parameter $\delta$ measures input bias, and $\delta = 0$ means unbiased inputs. Set $\beta = qc + (1-q)v$ and $q^* = v/(v - c) \in (1/2, 1)$, so $1 - q^*$ is the critical crosstalk level. Write $\mu_1 \ge \mu_2$ for the eigenvalues of $\mathbf{EC}$, which are real. When they are distinct, the equilibria are the origin and the eigenvectors of $\mathbf{EC}$ normalised so that $\mathbf w^T\mathbf C\mathbf w$ equals their eigenvalue. The pair for $\mu_1$ are the attractors and the pair for $\mu_2$ are the saddles ([Attractors and saddles of the two-input Oja rule](attractors-and-saddles-of-the-two-input-oja-rule.md)). Norms $|\mathbf w|$ are Euclidean.

**Proposition.** Let $\delta = 0$. If $q > q^*$ (little crosstalk), $\mu_1 = (2q-1)(v-c)$ with direction $w_2 = -w_1$: the attractors $\pm\sqrt{2q - 1}\,(1,-1)/\sqrt2$, of norm $\sqrt{2q - 1}$, are segregated (one input wins); the saddles lie on $w_2 = w_1$ with norm $1$. If $q < q^*$ (strong crosstalk), $\mu_1 = v + c$ with direction $w_2 = w_1$: the attractors $\pm(1,1)/\sqrt2$ have norm $1$ and are unsegregated; the saddles lie on $w_2 = -w_1$ with norm $\sqrt{2q - 1}$. If $q = q^*$, every line through the origin is invariant and carries two half-stable equilibria, which together form an ellipse of non-isolated equilibria.

## Proof sketch

On the line $w_2 = -w_1$, $\mathbf w^T\mathbf C\mathbf w = (v - c)|\mathbf w|^2$ and the eigenvalue is $(2q-1)(v-c)$, so the normalised equilibria have $|\mathbf w|^2 = 2q - 1$ (norm $1$ at $q = 1$, plain Oja); on $w_2 = w_1$ both sides equal $v + c$ and the norm is $1$. For $\delta = 0$ the slope $z = w_2/w_1$ obeys $\dot z = -\beta(z^2 - 1)$, and $\beta$ changes sign exactly at $q = q^*$. This swaps which of $z = \pm1$ is attracting and makes $\dot z \equiv 0$ at criticality.

## Sources

- Anca Raˇdulescu and Paul Adams, "Hebbian crosstalk and input segregation", *Journal of Theoretical Biology* 337 (2013), 133–149, <https://doi.org/10.1016/j.jtbi.2013.08.004>. Preprint version: arXiv:1207.7257 (2012), Proposition 2.5, <https://doi.org/10.48550/arXiv.1207.7257>.
