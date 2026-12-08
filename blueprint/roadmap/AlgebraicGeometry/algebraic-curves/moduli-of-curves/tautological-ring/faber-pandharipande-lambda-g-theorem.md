# The Faber–Pandharipande $\lambda_g$-theorem

For every genus $g \ge 1$, marking count $n \ge 1$, and non-negative integers $d_1, \dots, d_n$ with $\sum_{i=1}^n d_i = 2g - 3 + n$, the top Hodge integral $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \lambda_g$ equals a multinomial coefficient times a universal Bernoulli constant $b_g$.

Explicitly, define the positive rational constant

$$b_g := \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!} \qquad (g \ge 1),$$

so that $b_1 = \frac{1}{24}$, $b_2 = \frac{7}{5760}$, and $b_3 = \frac{31}{967680}$. The Faber–Pandharipande $\lambda_g$-theorem states that for all $g \ge 1$, $n \ge 1$, and $d_1, \dots, d_n \ge 0$ with $d_1 + \dots + d_n = 2g - 3 + n$,

$$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \lambda_g = \binom{2g - 3 + n}{d_1, \dots, d_n} b_g = \frac{(2g - 3 + n)!}{d_1! \cdots d_n!} \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!}.$$

In particular, setting $n = 1$ and $d_1 = 2g - 2$ gives $\int_{\overline{\mathcal{M}}_{g,1}} \psi_1^{2g-2} \lambda_g = b_g$, and the multinomial dependence on $(d_1, \dots, d_n)$ is forced by the string equation once the $n = 1$ evaluation is known for all $g \ge 1$ and the $d_i > 0$ cases are handled by virtual localization.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [The string equation for $\psi$-class intersection numbers](string-equation-for-psi-classes.md)
- [The dilaton equation for $\psi$-class intersection numbers](dilaton-equation-for-psi-classes.md)

## Expansion

This node is still to be expanded into modular steps:

- the $n = 1$ evaluation $\int_{\overline{\mathcal{M}}_{g,1}} \psi_1^{2g-2} \lambda_g = b_g$ from Hodge-integral localization on $\overline{\mathcal{M}}_{g,0}(\mathbb{P}^1, d)$ (Faber–Pandharipande 2000, Theorem 2);
- torus-equivariant virtual localization on the space of degree-$d$ stable maps to $\mathbb{P}^1$ yielding the $\lambda_g$ recursion over partitions (Faber–Pandharipande 2003, §2–§4);
- verification of the combinatorial identity extracting the multinomial coefficient $\binom{2g-3+n}{d_1, \dots, d_n}$ (Faber–Pandharipande 2003, Theorem 1).

## Sources

- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), Theorem 2, pp. 173–199, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- C. Faber and R. Pandharipande, *Hodge integrals, partition matrices, and the $\lambda_g$ conjecture*, Ann. of Math. (2) 157 (2003), Theorem 1, pp. 97–124, [https://doi.org/10.4007/annals.2003.157.97](https://doi.org/10.4007/annals.2003.157.97).
