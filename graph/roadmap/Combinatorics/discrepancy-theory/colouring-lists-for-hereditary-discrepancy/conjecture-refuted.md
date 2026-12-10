# Negation of the polynomial-size colouring list conjecture, as a statement

There do not exist a real number
$C > 0$ and a natural number $k$ such that for all positive integers $n$ and $m$ and every real
$n \times m$ matrix $A$ there is a set $L$ of at most $m^k$ sign vectors in $\{-1, 1\}^m$ with
the following property: for every set $S$ of columns of $A$ some $\varepsilon \in L$ satisfies
$\left|\sum_{j \in S} A_{ij} \varepsilon_j\right| \le C \operatorname{herdisc}(A)$ for every row
$i$, where $\operatorname{herdisc}(A)$ is the hereditary discrepancy of $A$.

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Remarks

**The source's claims beyond the statement above.** The AIM problem list (AimPL, Hereditary discrepancy and factorization norms, Problem 1.85) records: "This was
answered in the negative. Counterexample is a simple set system comprising of $\sqrt{n}$ disjoint rows of
size $\sqrt{n}$ each."

## Sources

- AimPL: Hereditary discrepancy and factorization norms, Problem 1.85 (Polysize list of colorings), http://aimpl.org/hereddiscrep/1/.
