# Frame potential characterization of unitary t-designs

For any probability distribution $\nu$ on $U(d)$ and integer $t \ge 1$, the $t$-th frame potential $\mathcal{F}_\nu^{(t)} = \mathbb{E}_{U, V \sim \nu}[|\operatorname{Tr}(U^\dagger V)|^{2t}]$ is bounded below by the Haar value $\mathcal{F}_{\mathrm{Haar}}^{(t)}$ (equal to $t!$ whenever $t \le d$), with equality if and only if $\nu$ is an exact unitary $t$-design.

Let $d \ge 1$ and $t \ge 1$ be integers, and let $\nu$ be a probability measure on the unitary group $U(d)$. Define the *$t$-th unitary frame potential* of $\nu$ by

$$
\mathcal{F}_\nu^{(t)} = \iint_{U(d) \times U(d)} \bigl|\operatorname{Tr}(U^\dagger V)\bigr|^{2t}\, d\nu(U)\, d\nu(V) = \mathbb{E}_{U, V \sim \nu}\Bigl[\bigl|\operatorname{Tr}(U^\dagger V)\bigr|^{2t}\Bigr].
$$

(Gross–Audenaert–Eisert 2007; Roberts–Yoshida 2017) Let $M_\nu^{(t)} = \mathbb{E}_{U \sim \nu}[U^{\otimes t} \otimes \bar{U}^{\otimes t}]$ and $M_{\mathrm{Haar}}^{(t)} = \int_{U(d)} U^{\otimes t} \otimes \bar{U}^{\otimes t}\,d\mu_H(U)$ be the $t$-fold moment operators. Then:

**(1) Exact Hilbert–Schmidt defect identity.**

$$
\mathcal{F}_\nu^{(t)} - \mathcal{F}_{\mathrm{Haar}}^{(t)} = \bigl\|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\bigr\|_{\mathrm{HS}}^2 \ge 0.
$$

**(2) Design characterization and Haar value.** $\mathcal{F}_\nu^{(t)} \ge \mathcal{F}_{\mathrm{Haar}}^{(t)}$ for every distribution $\nu$ on $U(d)$, with equality if and only if $\nu$ is an exact unitary $t$-design. Moreover, $\mathcal{F}_{\mathrm{Haar}}^{(t)}$ equals the number of permutations in $S_t$ with longest increasing subsequence at most $d$, and in particular

$$
\mathcal{F}_{\mathrm{Haar}}^{(t)} = t! \qquad \text{whenever } t \le d.
$$

For $t = 2$ and $d \ge 2$, $\mathcal{F}_{\mathrm{Haar}}^{(2)} = 2$; for $t = 3$ and $d \ge 3$, $\mathcal{F}_{\mathrm{Haar}}^{(3)} = 6$ (and for $d = 2$, $t = 3$, $\mathcal{F}_{\mathrm{Haar}}^{(3)} = 5$).

## Proof sketch

Observe that $\mathcal{F}_\nu^{(t)} = \operatorname{Tr}\bigl((M_\nu^{(t)})^\dagger M_\nu^{(t)}\bigr) = \|M_\nu^{(t)}\|_{\mathrm{HS}}^2$. Because $M_{\mathrm{Haar}}^{(t)}$ is the orthogonal projector onto the $U(d)$-invariant subspace of $(\mathbb{C}^d)^{\otimes t} \otimes (\overline{\mathbb{C}^d})^{\otimes t}$, it satisfies $(M_{\mathrm{Haar}}^{(t)})^\dagger = M_{\mathrm{Haar}}^{(t)} = (M_{\mathrm{Haar}}^{(t)})^2$ and $M_{\mathrm{Haar}}^{(t)} M_\nu^{(t)} = M_{\mathrm{Haar}}^{(t)}$. Hence $\|M_\nu^{(t)} - M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{HS}}^2 = \|M_\nu^{(t)}\|_{\mathrm{HS}}^2 - \|M_{\mathrm{Haar}}^{(t)}\|_{\mathrm{HS}}^2 = \mathcal{F}_\nu^{(t)} - \mathcal{F}_{\mathrm{Haar}}^{(t)} \ge 0$, vanishing if and only if $M_\nu^{(t)} = M_{\mathrm{Haar}}^{(t)}$. By Schur–Weyl duality, $\mathcal{F}_{\mathrm{Haar}}^{(t)} = \operatorname{Tr}(M_{\mathrm{Haar}}^{(t)}) = \dim \operatorname{End}_{U(d)}((\mathbb{C}^d)^{\otimes t}) = \sum_{\lambda \vdash t,\, \ell(\lambda) \le d} (f^\lambda)^2$, which by the Robinson–Schensted correspondence equals $t!$ when $t \le d$ (and $5$ for $d = 2, t = 3$ since $\lambda = (1,1,1)$ has $\ell(\lambda) = 3 > 2$).

## Depends on

- [Unitary t-designs and the 2-design Weingarten integration formula](unitary-t-designs-and-weingarten-integration.md)

## Proof depends on

- [Unitary t-designs and the 2-design Weingarten integration formula](unitary-t-designs-and-weingarten-integration.md)

## Sources

- D. Gross, K. Audenaert and J. Eisert, *Evenly distributed unitaries: on the structure of unitary designs*, J. Math. Phys. 48 (2007), 052104, Section III, Theorem 2. <https://doi.org/10.1063/1.2716992>
- D. A. Roberts and B. Yoshida, *Chaos and complexity by design*, J. High Energy Phys. 2017 (2017), 121, Section 2, Theorem 1. <https://doi.org/10.1007/JHEP04(2017)121>
