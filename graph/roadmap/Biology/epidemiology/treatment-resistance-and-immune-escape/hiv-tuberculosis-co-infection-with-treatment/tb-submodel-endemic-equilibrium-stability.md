# TB submodel endemic equilibrium stability

This page concerns the TB-only submodel of an HIV–TB co-infection model with treatment. It asks whether the equilibrium at which TB persists, which exists when the TB reproduction number exceeds one, attracts nearby solutions.

**Setting.** A population with recruitment $\Lambda$ and natural death rate $d$ consists of susceptibles $S$ and three TB classes, namely latent $T_L$, active $T_I$ and under treatment $T_T$, with $N = S + T_L + T_I + T_T$. Here $\beta e$ is the effective TB contact rate. Latent TB progresses at rate $k_1$, active TB is treated at rate $r$ and treated individuals recover to $S$ at rate $r_1$, and $d_T$ is the TB-induced death rate. People under treatment do not transmit TB. The TB-only submodel is

$$ \dot S = \Lambda - \frac{\beta e S T_I}{N} - dS + r_1 T_T, \quad \dot T_L = \frac{\beta e S T_I}{N} - (d+k_1)T_L, \quad \dot T_I = k_1 T_L - (d+d_T+r)T_I, \quad \dot T_T = rT_I - (r_1+d+d_T)T_T. $$

Its reproduction number, computed at the disease-free state $S = \Lambda/d$ where $N = \Lambda/d$, is

$$ \mathcal R_0^T = \frac{\beta e\,k_1}{(d+k_1)(d+r+d_T)}. $$

When $\mathcal R_0^T > 1$ the submodel has a unique endemic equilibrium, that is, a unique equilibrium $E_1^T = (\hat S, \hat T_L, \hat T_I, \hat T_T)$ with $\hat T_I > 0$ ([Unique endemic equilibrium of the TB submodel](unique-endemic-equilibrium-of-the-tb-submodel.md)).

**Theorem.** When $\mathcal R_0^T > 1$, the endemic equilibrium of the TB-only submodel is $E_1^T$, which is locally asymptotically stable.

## Depends on

- [Next-generation basic reproduction number](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Unique endemic equilibrium of the TB submodel](unique-endemic-equilibrium-of-the-tb-submodel.md)

## Proof depends on

None.

## Sources

- Sachin Kumar and Shikha Jain, "Assessing the Effects of Treatment in HIV-TB Co-infection Model", arXiv:1709.10353 (2017): Section 2 (model), Section 3 (TB submodel, Theorem 3.4). <https://doi.org/10.48550/arXiv.1709.10353> Published version: Eur. Phys. J. Plus (2018) 133: 294, <https://doi.org/10.1140/epjp/i2018-12117-8>.
