# One-step allele counts in a seed-bank generation

**Lemma (Blath et al., proof of Proposition 2.2).** In the Wright–Fisher model with a geometric seed bank, let $N,M$ be the positive active and dormant population sizes, and let the integer $0\le c\le\min(N,M)$ be the number of seeds that germinate and are replaced. Let $y$ be the initial dormant frequency of type $a$. Write $Z$ for the number of type-$a$ seeds that germinate, $U$ for the number of type-$a$ offspring produced directly into the active population, and $V$ for the number of newly produced type-$a$ dormant seeds. If $X_1^N$ and $Y_1^M$ are the next active and dormant frequencies of type $a$, then

$$
NX_1^N=U+Z,\qquad MY_1^M=My-Z+V.
$$

## Proof

Every germinating type-$a$ seed contributes one active individual and leaves the dormant population. Thus the active count is $U+Z$, and exactly $My-Z$ of the original type-$a$ seeds remain dormant. The $V$ new type-$a$ seeds are added to those retained seeds.

## Depends on

- [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, Definition 2.1, equation (2.1), Remark 2.3 and proof of Proposition 2.2; Appendix, proof of Proposition A.1, count identities immediately before (A.1).
