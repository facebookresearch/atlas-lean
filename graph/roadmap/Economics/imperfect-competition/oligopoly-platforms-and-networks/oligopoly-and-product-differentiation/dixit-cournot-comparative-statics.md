# Dixit comparative statics for oligopoly

Dixit's comparative statics show how a cost shock to one Cournot firm propagates. At an interior equilibrium with strategic substitutes, a rise in one firm's marginal cost lowers its output and profit, raises every rival's output and profit, and lowers industry output.

**Setting.** Consider the Cournot game with $n\ge2$ firms and constant marginal costs, $C_i(q)=c_iq$, and $P$ twice continuously differentiable with $P'<0$ near the equilibrium. Let $q^*$ be a Cournot equilibrium with $q_i^*>0$ for all $i$ and total $Q^*$.

**Theorem (Dixit 1986).** Suppose strategic substitutability holds at $q^*$:

$$
a_i=P'(Q^*)+q_i^*P''(Q^*)<0\qquad\text{for all }i .
$$

The interior first-order solution extends to a continuously differentiable path $q^*(c)$ near $c$. If outputs are restricted to compact feasible intervals containing the baseline choices in their interiors and each baseline best reply is globally unique, this is locally an equilibrium path: all best replies stay near the baseline by compactness and continuity, and the local objective is strictly concave there. Along this path, for every $j\ne 1$,

$$
\frac{\partial q_1^*}{\partial c_1}<0,\quad \frac{\partial Q^*}{\partial c_1}<0,\quad \frac{\partial q_j^*}{\partial c_1}>0,\quad \frac{\partial \pi_1^*}{\partial c_1}<0,\quad \frac{\partial \pi_j^*}{\partial c_1}>0 .
$$

**Proof.** Write $P'=P'(Q^*)<0$ and $s_i=a_i/P'>0$. Differentiating the first-order conditions $P(Q)+q_iP'(Q)=c_i$ gives $a_i\,dQ+P'\,dq_i=dc_i$. Summing over $i$ yields $dQ\,(1+\sum_is_i)=\sum_idc_i/P'$; the factor $1+\sum_is_i$ exceeds $1$, so the Jacobian is nonsingular, the implicit function theorem applies, and $\partial Q^*/\partial c_1=1/\big(P'(1+\sum_is_i)\big)<0$. For $j\ne 1$, $\partial q_j^*/\partial c_1=-s_j\,\partial Q^*/\partial c_1>0$, while

$$
\frac{\partial q_1^*}{\partial c_1}=\frac{1}{P'}\Big(1-\frac{s_1}{1+\sum_is_i}\Big)<0 .
$$

By the envelope theorem, $\partial\pi_j^*/\partial c_1=q_j^*P'\,\partial Q^*_{-j}/\partial c_1$ with $\partial Q^*_{-j}/\partial c_1=\partial Q^*/\partial c_1-\partial q_j^*/\partial c_1<0$, which is positive; and $\partial\pi_1^*/\partial c_1=-q_1^*+q_1^*P'\,\partial Q^*_{-1}/\partial c_1<0$ because $\partial Q^*_{-1}/\partial c_1>0$. Second-order conditions $2P'+q_iP''=P'+a_i<0$ hold automatically.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Dixit (1986), Comparative Statics for Oligopoly, International Economic Review 27](https://doi.org/10.2307/2526609)
