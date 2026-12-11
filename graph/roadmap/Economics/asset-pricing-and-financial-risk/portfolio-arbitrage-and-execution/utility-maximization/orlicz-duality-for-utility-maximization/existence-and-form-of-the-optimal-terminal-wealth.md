# Existence and form of the optimal terminal wealth

In the [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md), assume (A1) and (A2), and suppose some $W \in L^{\hat u}_+$ satisfies $\sup_{k \in \mathcal K^W} E[u(x + k)] < u(\infty)$ for some $x > a$. Then $\mathcal N^W \ne \emptyset$ and, for all $x > a$:

1.

    $$U^W(x) = U^W_\Phi(x) = \min_{\lambda > 0,\ Q \in \mathcal N^W}\big(\lambda(x + \|Q_s\|) + E[\Phi(\lambda\,dQ_r/dP)]\big);$$

2. the problem $U^W_\Phi(x)$ has a unique solution $f_x = -\Phi'(\lambda^*\,dQ^*_r/dP) \in \mathcal K^W_\Phi(x)$, where $\lambda^*$ is unique and $Q^*$ is unique in its regular part among the dual minimizers, and $U^W_\Phi(x) = E[u(f_x)]$;
3. $E_{Q^*_r}[f_x] = x + \|Q^*_s\|$.

## Depends on

- [Orlicz space setting for utility maximization](orlicz-space-setting-for-utility-maximization.md)

## Proof depends on

- [Orlicz duality theorem for utility maximization](orlicz-duality-theorem-for-utility-maximization.md)

## Proof route

Under (A2) the dual minimum is attained on $\mathcal N^W$, and every admissible terminal gain with finite expected utility lies in $\mathcal K^W_\Phi(x)$, which gives $U^W \le U^W_\Phi$ bounded by the dual value. For the dual minimizer, $\lambda^*$ is the unique root of

$$x + \|Q^*_s\| + E[\frac{dQ^*_r}{dP}\Phi'(\lambda\frac{dQ^*_r}{dP})] = 0$$

so $f_x = -\Phi'(\lambda^*\,dQ^*_r/dP)$ satisfies the budget equation and attains the dual value by Fenchel's equality; a first-order inequality for the dual minimizer over $\mathcal N^W$ shows $f_x \in \mathcal K^W_\Phi(x)$.

## Sources

- S. Biagini and M. Frittelli, "A unified framework for utility maximization problems: an Orlicz space approach", *The Annals of Applied Probability* 18(3):929–966, 2008, <https://doi.org/10.1214/07-AAP469>, read from the IMS electronic reprint arXiv:0806.2582v1, which differs from the original only in pagination and typographic detail: Section 4, (33), Propositions 25 and 26, Lemmas 27 and 28, and Theorem 29 with its proof.
