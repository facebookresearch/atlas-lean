# Codes of realizable binary samples

Fix a computable bijection $S\mapsto\langle S\rangle$ from finite sequences in $\mathbb N\times\{0,1\}$ to $\mathbb N$. For a class $\mathcal H$ of total computable functions $\mathbb N\to\{0,1\}$, its **set of realizable sample codes** is

$$
B_{\mathcal H}=\{\langle S\rangle : \exists h\in\mathcal H,\ \forall (x,y)\text{ in }S,\ h(x)=y\}.
$$

The same hypothesis must give every listed label. Samples may repeat inputs and may be empty.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, samples and 0-1 loss; §4.2, Lemma 14 and the encoding in the proof of Proposition 15.
