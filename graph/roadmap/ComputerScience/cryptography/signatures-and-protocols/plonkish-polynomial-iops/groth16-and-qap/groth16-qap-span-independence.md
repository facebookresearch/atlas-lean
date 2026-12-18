# Laurent-polynomial separation in the Groth16 verification equation

Any formal linear combination of Groth16 reference-string monomials satisfying the verification equation as a Laurent-polynomial identity in $(\alpha, \beta, \gamma, \delta, X)$ forces its extracted coefficients to satisfy the QAP divisibility relation.

Let $\mathcal{Q} = (\mathbb{F}_p, \ell, \{u_i, v_i, w_i\}_{i=0}^m, Z)$ be a QAP of degree $d \ge 1$, and treat $\alpha, \beta, \gamma, \delta, X$ as formal indeterminates over $\mathbb{F}_p$. Suppose Laurent polynomials $A, C \in \mathrm{span}_{\mathbb{F}_p}(\sigma_1)$ and $B \in \mathrm{span}_{\mathbb{F}_p}(\sigma_2)$ formed from the Groth16 SRS basis elements satisfy the formal polynomial identity

$$
A B = \alpha \beta + \sum_{i=0}^\ell a_i (\beta u_i(X) + \alpha v_i(X) + w_i(X)) + C \delta
$$

in $\mathbb{F}_p[\alpha, \beta, \gamma^{\pm 1}, \delta^{\pm 1}, X]$ for a public statement $(a_1, \dots, a_\ell) \in \mathbb{F}_p^\ell$ (with $a_0 = 1$). Then:

1. The coefficients $A_\alpha, B_\beta \in \mathbb{F}_p$ of $\alpha$ in $A$ and $\beta$ in $B$ satisfy $A_\alpha B_\beta = 1$ (so both are nonzero).
2. Every coefficient of $\gamma^{-1}$ and $\delta^{-1}$ terms in $A$ vanishes, and the witness coefficients $a_i = C_{\mathrm{wit}, i} \in \mathbb{F}_p$ ($\ell < i \le m$) and quotient polynomial $h(X) = \sum_{j=0}^{d-2} C_{h, j} X^j$ read from $C$ satisfy the exact QAP divisibility identity

$$
\left(\sum_{i=0}^m a_i u_i(X)\right)\left(\sum_{i=0}^m a_i v_i(X)\right) - \sum_{i=0}^m a_i w_i(X) = h(X) Z(X).
$$

## Proof sketch

Compare coefficients of independent Laurent monomials in $(\alpha, \beta, \gamma, \delta)$ on both sides. The unique source of $\alpha \beta$ on the left is $A_\alpha B_\beta$, forcing $A_\alpha B_\beta = 1$; rescaling $(A, B)$ by $(A_\alpha^{-1}, A_\alpha)$ leaves $A B$ invariant and normalizes $A_\alpha = B_\beta = 1$. Because $\gamma$ appears only in $\sigma_1$ as $\gamma^{-1}$ and in $\sigma_2$ as $\gamma$, and no $\gamma$ term appears on the right-hand side, matching $\alpha \gamma$ and $\gamma^{-1} \beta$ forces $B_\gamma = 0$ and the $\gamma^{-1}$-part of $A$ to vanish. Matching $\beta^2$, $\beta X^j$, $\alpha X^j$, and $\delta^{-1} \beta$ eliminates the remaining cross terms in $A$, identifies the polynomial parts $A(X) = \sum_{i=0}^m a_i u_i(X)$ and $B(X) = \sum_{i=0}^m a_i v_i(X)$ from the $\beta$ and $\alpha$ terms, and equates the $(\alpha^0 \beta^0 \gamma^0 \delta^0)$ term to the exact QAP equation.

## Depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)

## Proof depends on

- [Groth16 pairing-based preprocessing zk-SNARK](groth16-nizk-construction.md)
- [Quadratic arithmetic programs (QAP)](quadratic-arithmetic-program.md)

## Sources

- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments", *EUROCRYPT 2016*, LNCS 9666, Section 3.2 ([DOI 10.1007/978-3-662-49896-5_11](https://doi.org/10.1007/978-3-662-49896-5_11)).
- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992, Section 7 (Theorems 6 and 7) ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
