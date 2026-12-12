# Townsend Costly State Verification and Standard Debt

Consider the costly state verification model, with deterministic contracts $(S,R)$ between a borrower who privately observes the return $x$ of a project and a lender who can verify $x$ at cost $c > 0$.

**Theorem (Townsend, 1979; Gale and Hellwig, 1985).**

1. If $S\neq X$, a deterministic contract $(S,R)$ is incentive compatible if and only if the repayment is constant off the verification set, say $R(x)=D$ for every $x\notin S$, and $R(x)\le D$ for every $x\in S$ with $x\ge D$. In particular the lender's payment cannot depend on the realized return in the states that are not verified.

2. In the contracting program of the costly state verification model:

    (a) (Townsend) an optimal deterministic incentive-compatible contract exists and can be chosen with verification set equal to a lower interval $S=\lbrace x\in X:x\lt D\rbrace$ and constant repayment $R(x)=D$ for every $x\notin S$;

    (b) (Gale and Hellwig) when both parties are risk neutral, the optimal contract moreover has $R(x)=x$ for every $x\in S$, so it is a standard debt contract with face value $D$ and full seizure of the return in default.

The theorem explains the debt form of external finance as the cheapest way to provide the lender with a return when verifying the borrower's return is costly: verification is confined to the states in which the fixed promise cannot be met.

## Depends on

- [Costly State Verification and Banking Models](costly-state-verification-and-banking-models.md)

## Proof depends on

- [Costly State Verification and Banking Models](costly-state-verification-and-banking-models.md)

## Expansion

A proof must establish both parts. For the first part: if $R$ took two different values on the complement of $S$, the borrower in either of those states would announce the state with the smaller payment, and since neither announcement is verified the deviation is undetected; conversely, with $R$ constant off $S$ and $R(x)\le D$ on verified states where $D$ is affordable, no announcement improves on the truth. For part 2(a), a proof must work with the contracting program of the model page and show that any optimal incentive-compatible contract can be replaced, without loss, by one whose verification set is the lower interval $\lbrace x\lt D\rbrace$: shifting verification from a high state to a lower state where the fixed payment is infeasible keeps the lender's expected return and the incentive constraints while not increasing the expected verification cost. For part 2(b), with both parties risk neutral, a proof must show that raising $R$ to $x$ on $S$ and lowering $D$ so as to keep the participation constraint binding shrinks the verification set and the expected verification cost, so that full seizure in default is optimal.

## Sources

- Robert M. Townsend, "Optimal contracts and competitive markets with costly state verification", *Journal of Economic Theory* 21(2):265–293, 1979, [doi:10.1016/0022-0531(79)90031-0](https://doi.org/10.1016/0022-0531(79)90031-0).
- Douglas Gale and Martin Hellwig, "Incentive-Compatible Debt Contracts: The One-Period Problem", *The Review of Economic Studies* 52(4):647–663, 1985, [doi:10.2307/2297737](https://doi.org/10.2307/2297737).
