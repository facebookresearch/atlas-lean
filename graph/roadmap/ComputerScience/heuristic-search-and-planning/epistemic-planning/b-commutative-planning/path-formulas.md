# Path formulas for meta-chains

Fix agents $0,1,2$, the atom set $P=\{p_1,p_2,p_3,r\}$ and $p\in P$. Write $\Box_i\varphi$ for agent $i$ knowing $\varphi$, and $\Diamond_i\varphi$ for $\neg\Box_i\neg\varphi$. The formulas $\lambda_h(p),\mu_h(p),\tau_h(p)$ are defined recursively for $h\in\mathbb N$. Suppressing their common argument $p$, the initial formulas are

$$
\begin{aligned}
\lambda_0 &= p\land\Box_0\neg r\land\Box_1\neg r,\\
\mu_0 &= p\land\Diamond_2\lambda_0\land\neg\lambda_0,\\
\tau_0 &= p\land r\land(\Diamond_0\mu_0\lor\Diamond_1\mu_0).
\end{aligned}
$$

At a successor index they are

$$
\begin{aligned}
\lambda_{h+1} &= p\land\neg r\land\neg\mu_h\land(\Diamond_0\mu_h\lor\Diamond_1\mu_h),\\
\mu_{h+1} &= p\land\Diamond_2\lambda_{h+1}\land\neg\lambda_{h+1},\\
\tau_{h+1} &= p\land r\land(\Diamond_0\mu_{h+1}\lor\Diamond_1\mu_{h+1}).
\end{aligned}
$$

## Depends on

- [Epistemic formulas](../../../../Logic/modal-logic/epistemic-logic/formula.md)

## Proof depends on

None.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2, Definition B.2](https://arxiv.org/pdf/2307.15485v1#page=11), including the three successor clauses below Figure 4.
