# Lundberg's inequality for the classical risk process

In the [classical risk process](classical-risk-process-from-claim-epochs.md), suppose $\Pr(X_1>0)>0$, $c>\lambda\mathbb E[X_1]$, and for some $r_0>0$ the moment $M_X(r_0)=\mathbb E[e^{r_0 X_1}]$ is finite with $\lambda(M_X(r_0)-1)-c r_0>0$. Let $R\in(0,r_0)$ be the positive adjustment coefficient characterized by $\lambda(M_X(R)-1)=cR$. Then for every initial reserve $u\ge 0$,

$$\psi(u)=\Pr\{U_t<0\text{ for some }t\ge 0\}\le e^{-Ru}.$$

Here ruin means strictly negative capital. For the exponential-claim case, see [Ultimate ruin for exponential claims](ultimate-ruin-for-exponential-claims.md).

## Depends on

- [Classical risk process from claim epochs](classical-risk-process-from-claim-epochs.md): the reserve and ultimate ruin probability.
- [Existence and uniqueness of the adjustment coefficient](the-adjustment-coefficient/existence-and-uniqueness-of-the-adjustment-coefficient.md): the positive root with a finite exponential moment.

## Proof depends on

- [Strict ruin occurs at a claim epoch](strict-ruin-occurs-at-a-claim-epoch.md): strict ruin is a countable union over positive-indexed claims.
- [Exponential martingale at claim epochs](exponential-martingale-at-claim-epochs.md): the martingale starts at $e^{-Ru}$ and is strictly above one at ruin.
- [Ville's maximal inequality](../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/anytime-valid-confidence-sequences/ville/ville-maximal-ineq.md): use the event of ever reaching threshold one, which contains the strict ruin event. This use of Ville does not replace occurrence of a crossing by an assertion about an unattained supremum.

## Sources

- R. Kaas, M. Goovaerts, J. Dhaene and M. Denuit, *Modern Actuarial Risk Theory*, Springer; [author recap of Chapters 1–6](https://www1feb-uva.nl/ke/act/people/kaas/Recap123456.pdf), entry “Lundberg inequality”. The recap prints a strict bound; this page states the weak bound supplied by the claim-epoch maximal-inequality argument.
