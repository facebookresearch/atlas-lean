# Candogan–Bimpikis–Ozdaglar optimal pricing in networks

A monopolist selling a divisible good to consumers with linear local consumption externalities sets optimal discriminatory prices equal to a common base price plus a term driven by the asymmetry of influence and the Bonacich centrality of the symmetrised network.

**Setting.** Consumers $i=1,\dots,n$ choose consumption $x_i$ with utility $a x_i-bx_i^2+x_i\sum_j g_{ij}x_j-p_ix_i$, where $G=(g_{ij})\ge 0$ has $g_{ii}=0$, $a>c>0$, $b>0$, and the monopolist's unit cost is $c$. Assume $2b$ exceeds every row sum and every column sum of $G$, so that $\rho(G)<2b$ and $\rho(\bar G)<2b$ for $\bar G=(G+G^{\top})/2$. Given prices $p$, consumption is the solution of the consumers' first-order system, $x(p)=(2bI-G)^{-1}(a\mathbf 1-p)$, and the monopolist maximises $\Pi(p)=(p-c\mathbf 1)^{\top}x(p)$ over $p\in\mathbb R^n$.

**Theorem (Candogan, Bimpikis and Ozdaglar 2012).** The profit-maximising price vector is unique and equals

$$
p^*=\frac{a+c}{2}\mathbf 1+\frac{a-c}{8b}\,(G-G^{\top})\,b\Big(\bar G,\frac{1}{2b}\Big),
$$

with induced consumption $x^*=\dfrac{a-c}{4b}\,b\big(\bar G,\tfrac{1}{2b}\big)>0$. In particular, if $G$ is symmetric the optimal price is the uniform price $(a+c)/2$.

**Proof sketch.** Substitute $p=a\mathbf 1-(2bI-G)x$ to write $\Pi=(a-c)\mathbf 1^{\top}x-x^{\top}(2bI-G)x$, which is strictly concave because $2bI-\bar G$ is positive definite. The first-order condition gives $x^*=\tfrac{a-c}{2}(2bI-\bar G)^{-1}\mathbf 1$, and back-substitution with $2bI-G=(2bI-\bar G)-\tfrac12(G-G^{\top})$ yields $p^*$.

## Depends on

- [Bonacich centrality](bonacich-centrality.md)

## Proof depends on

- [Bonacich centrality](bonacich-centrality.md)

## Sources

- Candogan, O., Bimpikis, K. and Ozdaglar, A. (2012). Optimal pricing in networks with externalities. Operations Research 60(4), 883–905. [doi:10.1287/opre.1120.1066](https://doi.org/10.1287/opre.1120.1066)
