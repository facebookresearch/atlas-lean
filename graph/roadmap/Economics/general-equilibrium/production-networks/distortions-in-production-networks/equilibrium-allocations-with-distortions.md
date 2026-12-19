# Equilibrium allocations with distortions

**Theorem.** In a [production network with distortions](production-network-with-distortions.md), an allocation is part of an equilibrium in state $s$ if and only if, with net outputs $q_i = \psi_i z_iF_i(\ell_i, x_i)$ and $x_i = G_i(\mathbf x_i)$,

$$V'(L) = \varphi_i\,U'(C)\,\frac{\partial C}{\partial c_i}\,\frac{\partial q_i}{\partial \ell_i}, \qquad \frac{\partial C/\partial c_j}{\partial C/\partial c_i} = \varphi_i\,\frac{\partial q_i}{\partial x_i}\,\frac{\partial G_i}{\partial x_{ij}} \quad \text{for all } i, j,$$

together with $L = \sum_i \ell_i$ and $q_i = c_i + \sum_j x_{ji}$.

In particular, a wasted distortion $\psi_i$ affects allocations exactly as a productivity shock does, and a rebated distortion $\varphi_i$ acts only as a wedge between prices and marginal products.

The same characterization holds in the *financial frictions economy*, in which there are no taxes and firms pay their working-capital costs with intra-period loans at gross rate $1 + r_i$ whose interest is rebated: there $\varphi_i = \frac{\theta_i - 1}{\theta_i}\,\frac{1}{1 + r_i}$ and $\psi_i = 1$.

## Depends on

- [Production network with distortions](production-network-with-distortions.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- derive the symmetric firm optimum: CES demand for each firm's output gives the price as the markup $\theta_i/(\theta_i - 1)$ over marginal cost, net of the tax;
- rewrite the household's first-order conditions and market clearing in net quantities $q_i$, which absorbs the discarded output $h_i$ into $\psi_i$;
- verify the converse, constructing prices and transfers from an allocation that satisfies the conditions;
- for the financial frictions economy, repeat with the loan cost $1 + r_i$ on all inputs in place of the tax.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 3, Propositions 1 and 2, equations (7)–(12), with proofs in the appendix. Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 9–11 and 44–47.
