# Cash and credit for a retained loss

A distributor can have enough credit to pay a loss but still bear every dollar of it. Keep two accounts: the loss retained under the policy, and the cash flows that finance it.

**Definition.** Suppose a nonnegative retained loss $R$ is due today. The firm has $b\geq 0$ of cash available **for losses**, after budgeting separately for the premium. It uses cash first and can borrow the entire shortfall. The cash used $C$ and principal drawn $D$ are

$$
C=\min(R,b),\qquad D=\max(R-b,0),\qquad C+D=R.
$$

When $R=b$ the firm uses the whole cash budget but borrows nothing. A loan with one end-of-period repayment, fixed rate $r\geq 0$ and no fees requires repayment $(1+r)D$. Principal $D$ already funded part of $R$; counting $R+(1+r)D$ as loss plus financing expense would count principal twice. Interest is $rD$. Keep dates explicit when comparing cash flows; this model assigns no interest or opportunity cost to cash.

For example, on a retained loss of 10,000 with cash of 4,000 the firm draws 6,000. At 5% it repays 6,300 one period later. The insurer's payment has not changed; the incremental financing expense is 300, not 6,300. If credit were limited to 5,000, the original funding assumption would fail and 1,000 would still be unfunded today.

## Depends on

- [Annual loss allocation](annual-loss-allocation.md): start with the policyholder's share, not gross loss.
- [Outstanding loan balance under amortization](../../interest-theory-and-fixed-income/loan-amortization/loan-balance.md): one period with one repayment.

## Proof depends on

This is a definition of a cash-first funding rule. The cash identity follows in the two cases $R\leq b$ and $R>b$; the [loan balance recursion](../../interest-theory-and-fixed-income/loan-amortization/loan-balance.md) at zero ending balance gives the repayment.

## Sources

- *Risk Management for Enterprises and Individuals*, [§4.5, “Risk Assumption”](https://biz.libretexts.org/Bookshelves/Finance/Risk_Management_for_Enterprises_and_Individuals/04%3A_Evolving_Risk_Management_-_Fundamental_Tools/4.05%3A_Risk_Management_Alternatives_-_The_Risk_Management_Matrix): the feasibility of retention depends in part on arrangements for paying losses. Cash first and unrestricted credit are assumptions of this exercise.
- OpenStax, *Principles of Finance*, [§7.2, “Single-Period Scenario”](https://openstax.org/books/principles-finance/pages/7-2-time-value-of-money-tvm-basics): one-period future value of principal. The amounts above illustrate the formula.
