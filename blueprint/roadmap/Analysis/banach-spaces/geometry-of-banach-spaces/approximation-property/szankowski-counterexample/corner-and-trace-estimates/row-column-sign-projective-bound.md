---
declaration: theorem
---

# Row-column sign averaging bounds a tensor block

For a finite group sum $\delta=\sum_{(a,b)\in H}f_{ab}\otimes z_{ab}$, suppose independent row and column sign changes leave both signed-sum norms equal to their unsigned-sum norms. Then $\|\delta\|_\pi\le\|\sum_Hf_{ab}\| \|\sum_Hz_{ab}\|$.

## Proof sketch

Average $(\sum_H\epsilon_a\eta_bf_{ab})\otimes(\sum_H\epsilon_a\eta_bz_{ab})$ over all row and column signs. Orthogonality of signs deletes every unequal label pair and leaves $\delta$. The invariant two norms bound the cost of each averaged rank-one tensor.

## Depends on

- [The operator associated to a projective tensor](../../tensor-trace-obstructions/tensor-associated-operator.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Lemma2 and identities(3.6)–(3.8), printed pp98–99.
