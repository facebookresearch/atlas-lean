# Deductibles, limits and annual loss allocation

One quote subtracts the deductible from each occurrence; another subtracts it once from the year's eligible losses. The same annual total can give different payments. Keep the occurrence amounts until the policy's unit of application is known.

**Definition.** The allocation of a year's gross loss is the ordered pair $(R,I)$ of retained loss and insurer payment, obtained as follows. Let one year have $n\geq 0$ distinct occurrences with eligible losses $x_1,\ldots,x_n\geq 0$. Let $u\geq 0$ be any additional, ineligible loss, counted nowhere in the list. The gross loss is $G=u+\sum_i x_i$. Assume full payment within the insured layer, no coinsurance and no other coverage. For an ordinary deductible $d\geq 0$ and payment limit $L>0$, write the payment on an input $x$ as

$$
h(x)=\min\{\max(x-d,0),L\}.
$$

Here $L$ is the **width** of the layer, not the ground-up loss where payment stops increasing: that loss is $d+L$. At or below $d$ the insurer pays nothing. Above $d+L$, the next dollar of loss is again the policyholder's. For an uncapped quote, omit the outer minimum.

- **Per occurrence:** reset both deductible and payment limit for each occurrence. With no annual cap, the year's insurer payment is $I_{\rm occ}=\sum_i h(x_i)$.
- **Annual aggregate:** apply both terms once per year, with no per-occurrence deductible or limit. The year's insurer payment is $I_{\rm agg}=h(\sum_i x_i)$.

In either case, retained loss is $R=G-I$: ineligible loss, deductibles, and eligible loss above the payment limits all stay with the policyholder. Since $0\leq h(x)\leq x$ for $x\geq 0$, both accounts have $R\geq u$ and $R+I=G$. If the list is empty, $I=0$ and $R=u$. The annual premium is paid for coverage; it does not belong in this loss identity. These are two specified contracts, not a rule for reading all policies.

## Depends on

- [Ceded loss](../../actuarial-mathematics/capped-loss-layers/ceded-loss.md) and [retained loss](../../actuarial-mathematics/capped-loss-layers/retained-loss.md): the insured layer and its complement.

## Proof depends on

This is a definition. The reconciliation follows by subtraction; the payment bound is the [capped-layer bound](../../actuarial-mathematics/deductible-limit-and-coinsurance-layer.md) at share one.

## Sources

- *Loss Data Analytics*, [§3.4.1, “Policy Deductibles”](https://openacttexts.github.io/Loss-Data-Analytics/ChapSeverity.html#S:PolicyDeduct) (ordinary deductible, per covered loss or per benefit period), and [§3.4.2, “Policy Limits”](https://openacttexts.github.io/Loss-Data-Analytics/ChapSeverity.html#S:PolicyLimits). In the combined formula the book's ground-up endpoint is $u$ in its notation, or $d+L$ here; its maximum payment is the endpoint minus the deductible.
- *Loss Data Analytics*, [§5.3, “Collective Risk Model”](https://openacttexts.github.io/Loss-Data-Analytics/ChapAggLossModels.html#S:AggLoss:CRM), and [§5.3.2, “Stop-loss Insurance”](https://openacttexts.github.io/Loss-Data-Analytics/ChapAggLossModels.html#stop-loss-insurance): sum the occurrence losses to obtain the aggregate, then apply the aggregate deductible. Applying the stated payment limit to that excess gives the capped aggregate quote above.
