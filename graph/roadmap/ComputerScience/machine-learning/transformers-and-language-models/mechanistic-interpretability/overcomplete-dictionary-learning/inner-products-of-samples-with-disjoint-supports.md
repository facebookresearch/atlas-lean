# Inner products of sparse samples with disjoint supports

Let $A\in\mathbb R^{n\times m}$ have unit columns and mutual coherence at most $\mu/\sqrt n$, with $\mu>0$. Consider two independent samples $Y=AX$ and $Y'=AX'$ from the same sparse coefficient law in $\Gamma$, with sparsity $k$ and magnitude bound $C$. Assume the active entries are independent and centred conditional on the supports $S,S'$ of $X,X'$, respectively.

As $n,m,k$ tend to infinity, suppose

$$
k\mu<\frac{\sqrt n}{C'\log n}
$$

for a sufficiently large constant $C'$ depending on $C$. For each pair of disjoint sets $U,V$ such that $\Pr(S=U,S'=V)>0$, and for a sufficiently large constant $\Delta$,

$$
\Pr\bigl(|\langle Y,Y'\rangle|<1/2\mid S=U,S'=V\bigr)\ge 1-n^{-\Delta}.
$$

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](../mutual-coherence-of-a-unit-norm-frame.md)
- [Overcomplete sparse dictionary and sparse autoencoder model](../sparse-autoencoder-and-dictionary-model.md)
- [Sparse coefficient laws and support moments for dictionary learning](sparse-coefficient-laws-and-support-moments.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional Probability](../../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- The Hanson–Wright inequality for quadratic forms in independent centred sub-Gaussian variables (Appendix A, Theorem 24, applied in the proof of Lemma 7).

## Sources

- S. Arora, R. Ge and A. Moitra, [*New Algorithms for Learning Incoherent and Overcomplete Dictionaries*](https://proceedings.mlr.press/v35/arora14.pdf), COLT 2014, PMLR 35, 779–806, §1, Definition 1 (scaling), §1.2, Definition 2 and remark (iii), §1.3, notation (probability convention), §2.1, Lemma 7, and Appendix A, proofs of Lemmas 7 and 25 (concentration and absolute coherence).
