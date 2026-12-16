# Quadratic arithmetic programs (QAP)

A quadratic arithmetic program encodes an arithmetic circuit relation over a finite field $\mathbb{F}$ as a polynomial divisibility condition modulo a target vanishing polynomial $Z(X)$.

Let $\mathbb{F}$ be a finite field, and let $d \ge 1$, $m \ge \ell \ge 0$ be integers. A *quadratic arithmetic program (QAP)* over $\mathbb{F}$ of degree $d$ and size $m$ with $\ell$ public inputs is a tuple

$$
\mathcal{Q} = \bigl(\mathbb{F},\, \ell,\, \{u_i(X), v_i(X), w_i(X)\}_{i=0}^m,\, Z(X)\bigr),
$$

where $Z(X) \in \mathbb{F}[X]$ is a monic polynomial of degree $d$ with $d$ distinct roots in $\mathbb{F}$ and each $u_i, v_i, w_i \in \mathbb{F}[X]$ has degree strictly less than $d$. The *QAP relation* $\mathcal{R}_{\mathcal{Q}}$ consists of pairs of public statements $(a_1, \dots, a_\ell) \in \mathbb{F}^\ell$ and private witnesses $(a_{\ell+1}, \dots, a_m) \in \mathbb{F}^{m - \ell}$ such that, setting $a_0 = 1$, there exists a quotient polynomial $h(X) \in \mathbb{F}[X]$ of degree at most $d - 2$ satisfying

$$
\left(\sum_{i=0}^m a_i u_i(X)\right)\left(\sum_{i=0}^m a_i v_i(X)\right) - \sum_{i=0}^m a_i w_i(X) = h(X) Z(X).
$$

## Depends on

- [Rank-1 constraint systems](../../relaxed-r1cs-folding-schemes/rank-one-constraint-system.md)

## Proof depends on

- [Rank-1 constraint systems](../../relaxed-r1cs-folding-schemes/rank-one-constraint-system.md)

## Sources

- R. Gennaro, C. Gentry, B. Parno, and M. Raykova, "Quadratic Span Programs and Succinct NIZKs without PCPs", *EUROCRYPT 2013*, LNCS 7881, Section 2.2 ([DOI 10.1007/978-3-642-38348-9_37](https://doi.org/10.1007/978-3-642-38348-9_37)).
- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments", *EUROCRYPT 2016*, LNCS 9666, Section 2.3 ([DOI 10.1007/978-3-662-49896-5_11](https://doi.org/10.1007/978-3-662-49896-5_11)).
