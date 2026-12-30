# TB submodel disease-free state: global stability

This page concerns the TB-only submodel of an HIV–TB co-infection model with treatment, which is obtained by removing all HIV-related classes. It asks when the TB-free state of this submodel attracts every solution with biologically meaningful initial data.

**Setting.** A population with recruitment $\Lambda$ and natural death rate $d$ consists of susceptibles $S$ and three TB classes, namely latent $T_L$, active $T_I$ and under treatment $T_T$, with $N = S + T_L + T_I + T_T$. Here $\beta e$ is the effective TB contact rate. Latent TB progresses at rate $k_1$, active TB is treated at rate $r$ and treated individuals recover to $S$ at rate $r_1$, and $d_T$ is the TB-induced death rate. People under treatment do not transmit TB. The TB-only submodel is

$$ \dot S = \Lambda - \frac{\beta e S T_I}{N} - dS + r_1 T_T, \quad \dot T_L = \frac{\beta e S T_I}{N} - (d+k_1)T_L, \quad \dot T_I = k_1 T_L - (d+d_T+r)T_I, \quad \dot T_T = rT_I - (r_1+d+d_T)T_T. $$

It is studied on the region $D_1 = \{(S, T_L, T_I, T_T) \in \mathbb R_+^4 : N \le \Lambda/d\}$, which is positively invariant. Its disease-free equilibrium is $E_0^T = (S, T_L, T_I, T_T) = (\Lambda/d, 0, 0, 0)$, where $N = \Lambda/d$, and its reproduction number is

$$ \mathcal R_0^T = \frac{\beta e\,k_1}{(d+k_1)(d+r+d_T)}. $$

**Theorem.** In the TB-only submodel, with reproduction number $\mathcal R_0^T$, write the submodel as $\dot X = F(X, I)$, $\dot I = G(X, I)$ with uninfected compartment $X = S$ and infected compartments $I$. If $\mathcal R_0^T < 1$ and conditions (H1)–(H2) of (3.5) of the source hold, namely (H1) the equilibrium $X^\ast = \Lambda/d$ of $\dot X = F(X, 0)$ is globally asymptotically stable, and (H2) $G(X, I) = AI - \hat G(X, I)$ with $\hat G(X, I) \ge 0$ on the region, where $A = D_I G(X^\ast, 0)$ has nonnegative off-diagonal entries, then the disease-free equilibrium is globally asymptotically stable on $D_1$.

## Depends on

- [Next-generation basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 2 (model), Section 3.1 (TB submodel, Theorem 3.2). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
