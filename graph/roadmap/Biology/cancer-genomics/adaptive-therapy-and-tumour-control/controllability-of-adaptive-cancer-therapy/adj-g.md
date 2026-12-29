# Coupling term `𝒢` of the adjoint phase equation

For real $d \times d$ matrices write $A : B = \sum_{i,j} A_{ij}B_{ij}$, and for a real array $\mathcal C = (\mathcal C_{ijkl})$ write $(\mathcal C A)_{ij} = \sum_{k,l} \mathcal C_{ijkl}A_{kl}$. Of the [data of the elastic phase-field control problem](control-problem.md) the following enter: the constants $\lambda_a, \lambda_p, \lambda_c$, the elasticity tensor $\mathcal C$, the constant $d \times d$ matrix $\mathcal E^*$ of Vegard's law, the potential $\Psi : \mathbb R \to \mathbb R$, and the functions $f, h, k : \mathbb R \to \mathbb R$ and $g : \mathbb R^{d \times d} \to \mathbb R$.

For drug doses $w_2, w_3$, a value $\varphi$ of the phase field, a value $\sigma$ of the nutrient, a stress $\mathcal W \in \mathbb R^{d \times d}$, adjoint values $p, q, r$ and an adjoint strain $\mathcal S \in \mathbb R^{d \times d}$, the **coupling term** of the adjoint phase equation is

$$\mathcal G = \Psi''(\varphi)\,q + (\lambda_a + w_2)\,k'(\varphi)\,p + q\,\mathcal C\mathcal E^* : \mathcal E^* - \lambda_p\,\sigma\,p\,\big(f'(\varphi)\,g(\mathcal W) - f(\varphi)\,g'(\mathcal W) : \mathcal C\mathcal E^*\big) + h'(\varphi)\,(\lambda_c\sigma - w_3)\,r + \mathcal C\mathcal E^* : \mathcal S,$$

where $g'(\mathcal W)$ is the [matrix of the partial derivatives](tensor-deriv.md) $\partial g/\partial A_{ij}$ at $\mathcal W$. A derivative counts as $0$ at a point where the function is not differentiable. In the [adjoint system](is-adjoint.md), $\mathcal S$ is the strain of the adjoint displacement.

The source prints a plus sign before $f(\varphi)\,g'(\mathcal W) : \mathcal C\mathcal E^*$. The minus sign is the one of its linearised system (4.3b): the stress $\mathcal W$ contains $-\varphi\,\mathcal C\mathcal E^*$, so its derivative in $\varphi$ is $-\mathcal C\mathcal E^*$.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15).
