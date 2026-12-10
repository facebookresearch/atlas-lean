# Cobb–Douglas prices with distortions

Specialize the [production network with distortions](production-network-with-distortions.md) to Cobb–Douglas technologies and preferences:

$$F_i(\ell_i, x_i) = \ell_i^{\alpha_i}x_i^{1-\alpha_i}, \qquad G_i(\mathbf x_i) = \prod_j x_{ij}^{g_{ij}}, \qquad C = \prod_i c_i^{v_i},$$

with $\alpha_i \in (0, 1]$, $g_{ij} \ge 0$, $\sum_j g_{ij} = 1$, $v_i \ge 0$ and $\sum_i v_i = 1$. Let $G = (g_{ij})$ and $\mathcal L = [I - \operatorname{diag}(\mathbf 1 - \alpha)G]^{-1}$. Suppose that in equilibrium each sectoral price is the reduced-form distortion's inverse times unit cost: $\varphi_i\,p_i = c_i(W, p)/a_i$, where $c_i(W, p) = \kappa_i W^{\alpha_i}\prod_j p_j^{(1-\alpha_i)g_{ij}}$ is the cost of the input bundle producing one unit at $a_i = 1$, with a positive constant $\kappa_i$.

**Theorem.** $\mathcal L$ exists, and

$$\log p - \log W\,\mathbf 1 = -\mathcal L(\log a + \log\varphi) + \kappa_p$$

for a constant vector $\kappa_p$ that depends only on $\alpha$, $G$ and $\kappa$.

**Proof.**

- *The inverse exists.* Each row $i$ of $\operatorname{diag}(\mathbf 1 - \alpha)G$ is nonnegative and sums to $1 - \alpha_i < 1$. So its spectral radius is below one, and $\mathcal L = \sum_n (\operatorname{diag}(\mathbf 1 - \alpha)G)^n$ converges.
- *The price system.* Taking logs of the pricing condition,

    $$\log p_i = \alpha_i\log W + (1 - \alpha_i)\sum_j g_{ij}\log p_j - \log a_i - \log\varphi_i + \log\kappa_i.$$

    Since $\alpha_i + (1-\alpha_i)\sum_j g_{ij} = 1$, subtracting $\log W$ from both sides gives

    $$\log p_i - \log W = (1 - \alpha_i)\sum_j g_{ij}(\log p_j - \log W) - \log a_i - \log\varphi_i + \log\kappa_i.$$

    In vector form,

    $$[I - \operatorname{diag}(\mathbf 1 - \alpha)G](\log p - \log W\mathbf 1) = -(\log a + \log\varphi) + \log\kappa.$$

    Multiplying by $\mathcal L$ gives the claim with $\kappa_p = \mathcal L\log\kappa$. ∎

The theorem is proved under the stated pricing hypothesis. That hypothesis is the form the first-order conditions of [equilibrium allocations with distortions](equilibrium-allocations-with-distortions.md) take under Cobb–Douglas technologies, which this page does not prove.

## Depends on

- [Production network with distortions](production-network-with-distortions.md)
- [Equilibrium allocations with distortions](equilibrium-allocations-with-distortions.md)

## Proof depends on

None.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 4.2, equation (15) and Lemma 1 with equation (16). Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 16–17.
