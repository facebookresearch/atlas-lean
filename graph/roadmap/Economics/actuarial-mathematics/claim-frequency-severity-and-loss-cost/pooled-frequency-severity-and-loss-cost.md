# Pooled claim frequency, mean severity and loss cost

For a finite portfolio with positive earned exposure and at least one claim, total loss per unit of exposure equals pooled claim frequency times pooled mean severity. Pool the counts and losses before dividing: exposure weights the frequency and loss cost, but claim count weights the severity.

**Lemma.** Use the [observed claim ratios](earned-exposure-and-claim-ratios.md) for finitely many disjoint classes, at least one, with positive earned exposure on the same basis. The [pooled claim record](pooled.md) of the classes lists the claims of all the classes, each once; set $E=\sum_j e_j$, $N=\sum_j n_j$ and $L=\sum_j L_j$, its earned exposure, claim count and total loss, so that $E>0$. The ratios $N/E$, $L/E$ and, when $N>0$, $L/N$ are the frequency, loss cost and mean severity of the pooled record. Then

$$
 \frac{N}{E}=\sum_j\frac{e_j}{E}f_j,\qquad
 \frac{L}{E}=\sum_j\frac{e_j}{E}c_j.
$$

If $N>0$, then for any reals $s_j$ such that $s_j$ is the observed mean severity of class $j$ whenever $n_j>0$,

$$
 \frac{L}{N}=\sum_{j:n_j>0}\frac{n_j}{N}s_j,
$$

the sum running only over the classes with claims. Whenever the pooled mean severity is defined, that is when $N>0$, $L/E=(N/E)(L/N)$. If every class is claim-free, then $N/E=0$ and $L/E=0$, and the pooled record has no mean severity.

**Proof.** In each exposure-weighted sum $e_j$ cancels. In the severity sum, cancel $n_j$ only in classes with claims. The omitted classes have $L_j=0$, so the remaining loss numerators still add to $L$. Finally cancel the positive portfolio count $N$. No independence, common severity distribution or frequency model is needed.

## Remarks

### Worked portfolio

These are illustrative observations for one accident year, at one valuation date. Earned exposure is in car-years. Count all reported claims; loss is gross paid indemnity on those claims to date, in dollars, excluding expenses and recoveries.

| Class | Car-years | Claims | Paid loss | Claims per car-year | Dollars per claim | Dollars per car-year |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 100 | 4 | 8,000 | 0.04 | 2,000 | 80 |
| B | 50 | 1 | 7,000 | 0.02 | 7,000 | 140 |
| C | 50 | 0 | 0 | 0 | Undefined | 0 |
| Pooled | 200 | 5 | 15,000 | 0.025 | 3,000 | 75 |

Directly, $15{,}000/200=75$ dollars per car-year. The exposure shares $(1/2,1/4,1/4)$ give frequency $0.5(0.04)+0.25(0.02)+0.25(0)=0.025$ and loss cost $0.5(80)+0.25(140)+0.25(0)=75$. Among classes with claims the claim shares are $4/5$ and $1/5$, giving mean severity $0.8(2{,}000)+0.2(7{,}000)=3{,}000$. The second route therefore gives $0.025(3{,}000)=75$.

Why not average the two observed class severities equally? That gives 4,500 dollars per claim and a spurious loss cost of 112.50. Dropping C from **exposure** instead gives $15{,}000/150=100$: C supplied 50 car-years of coverage. Its class loss cost is zero, but it has no severity to multiply by zero. Neither ratio per exposure extends to a portfolio with no earned exposure; that case is outside the lemma.

### From experience to a quote

The 75 is a historical paid loss cost, not an expected ultimate loss, an unpaid-claims balance or a price. For prediction, estimate unpaid losses and choose assumptions about future claim trends, coverage and the portfolio mix. A rate indication also needs provisions for claim handling, underwriting expenses and the target profit or contingency allowance. None of those amounts, or an individual policy's quoted premium, follows from this table.

## Sources

- G. Werner and C. Modlin, [*Basic Ratemaking*, 5th ed. (2016)](https://www.casact.org/sites/default/files/old/studynotes_werner_modlin_ratemaking.pdf), ch. 1, “Basic Insurance Ratios,” pp. 7–8 (“Frequency,” “Severity,” “Pure Premium (or Loss Cost)”); for the step from loss cost to a rate, ch. 8, “Pure Premium Method,” p. 141. The weighted formulas follow by applying those ratios to pooled totals; the class data above are illustrative, not the book's example.
