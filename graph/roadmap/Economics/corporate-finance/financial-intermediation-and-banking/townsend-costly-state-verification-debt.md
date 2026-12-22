# Optimality of standard debt under costly state verification

Work in the [costly state verification](costly-state-verification-contract.md) model: deterministic contracts $(S,R)$ satisfy limited liability $R(x)\le x$, the borrower's utility is strictly increasing, and $g(D)=\mathbb{E}[\min(x,D)]-c\,P(x\lt D)$ is the lender's expected net return from standard debt with face value $D$.

**Theorem (Townsend, 1979; Gale and Hellwig, 1985).**

1. Let $(S,R)$ be a deterministic contract with $S\ne X$. Then $(S,R)$ is incentive compatible if and only if there is a number $D$ such that $R(x)=D$ for every $x\notin S$ and $R(x)\le D$ for every $x\in S$. In that case every state $x\lt D$ lies in $S$, by limited liability, and the payment cannot depend on the realized return in the states that are not verified.

2. Suppose the borrower is risk neutral. If $K>\max_{D\in\mathbb{R}}g(D)$, no incentive-compatible contract satisfies the lender's participation constraint. If $K\le\max_{D\in\mathbb{R}}g(D)$, let $D^*=\min\{D\in\mathbb{R}:g(D)\ge K\}$, the smallest face value whose standard debt contract meets the participation constraint. Then there is an optimal contract that is a standard debt contract, namely the standard debt contract with face value $D^*$: its verification set is $\{x\in X:x\lt D^*\}$, it repays $D^*$ off that set, and it seizes the whole return $x$ on it.

The theorem explains the debt form of external finance as the cheapest way to provide the lender with a return when verifying the borrower's return is costly: verification is confined to the states in which the fixed promise cannot be met.

## Depends on

- [Costly state verification contract](costly-state-verification-contract.md)

## Expansion

The theorem is to be broken into the following child statements.

- Part 1, necessity: if $R$ took two different values off $S$, the borrower in the state with the larger payment would announce the other state undetected and, since $u$ is strictly increasing, strictly gain; and if $R(x)\gt D$ for some $x\in S$, announcing any state outside $S$ would be a strict gain.
- Part 1, sufficiency: with $R\equiv D$ off $S$ and $R\le D$ on $S$, an announcement outside $S$ costs $D$, an announcement in $S$ costs the same as the truth, and the truth costs at most $D$; limited liability forces every state $x\lt D$ into $S$.
- Lender's bound: by part 1 and limited liability, an incentive-compatible contract with $S\ne X$ and off-$S$ repayment $D$ has $R\le\min(x,D)$ and $S\supseteq\{x\lt D\}$, so the lender's expected net return is at most $g(D)$; a contract with $S=X$ gives the lender at most $\mathbb{E}[x]-c$. Hence the program is infeasible when $K>\max g$.
- Existence of $D^*$ and $g(D^*)=K$: the set $\{g\ge K\}$ is closed and bounded below, and continuity of $g$ gives $g(D^*)=K$ when $D^*>\underline{x}$, while $D^*=K$ when $K\le\underline{x}$.
- Part 2, optimality: with a risk-neutral borrower the objective is $\mathbb{E}[x]-\mathbb{E}[R(x)]$, the participation constraint gives $\mathbb{E}[R(x)]\ge K+c\,P(S)$, every feasible contract has $P(S)\ge P(x\lt D^*)$ by the lender's bound, and the standard debt contract with face value $D^*$ attains $\mathbb{E}[R(x)]=K+c\,P(x\lt D^*)$.

## Sources

- Robert M. Townsend, "Optimal contracts and competitive markets with costly state verification", *Journal of Economic Theory* 21(2):265–293, 1979, [doi:10.1016/0022-0531(79)90031-0](https://doi.org/10.1016/0022-0531(79)90031-0).
- Douglas Gale and Martin Hellwig, "Incentive-compatible debt contracts: the one-period problem", *The Review of Economic Studies* 52(4):647–663, 1985, [doi:10.2307/2297737](https://doi.org/10.2307/2297737).
