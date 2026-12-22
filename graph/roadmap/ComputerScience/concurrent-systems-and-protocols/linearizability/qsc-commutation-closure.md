# Commutation closure for quiescent sequential consistency

Let $P$ be a finite nonempty set of processes, let $\Sigma$ be a finite event alphabet with an owner $p(a)\in P$ for each $a\in\Sigma$, and let $\delta\notin\Sigma$ mark quiescence. Two symbols are independent exactly when both belong to $\Sigma$ and have distinct owners. For a language $L$ of finite words over $\Sigma\cup\{\delta\}$, its QSC commutation closure $\operatorname{Cl}_R(L)$, where $R$ is this independence relation, consists of the words obtained from a word of $L$ by zero or more swaps of adjacent independent symbols. In particular, no swap involves $\delta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Brijesh Dongol and Robert M. Hierons, "Decidability and complexity for quiescent consistency and its variations", Information and Computation 257 (2017), 1–21, doi:10.1016/j.ic.2017.09.012; arXiv:1511.08447v1, Section 2.3, p. 5, and Section 6, independence relation R and its closure, p. 17.
