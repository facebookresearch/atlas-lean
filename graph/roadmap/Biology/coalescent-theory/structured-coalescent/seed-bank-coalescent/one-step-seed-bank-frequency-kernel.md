# One-step seed-bank frequency kernel

**Theorem (Blath et al., Proposition 2.2, using the count identities in its proof).** Consider the Wright–Fisher model with a geometric seed bank of positive integer active and dormant sizes $N,M$ and with an integer $0\le c\le\min(N,M)$ seeds germinating and being replaced each generation. The germination sample, the parent choices of the $N-c$ active offspring and those of the $c$ new dormant seeds within a generation are assumed to use independent randomness, conditional on the initial configuration. The description of the model explicitly mentions independence between generations; here we specify the joint sampling law within one generation. For a positive integer $L$, put $I^L=\{j/L:j=0,\ldots,L\}$. Let $(x,y),(\bar x,\bar y)\in I^N\times I^M$ be starting and destination frequencies of type $a$, respectively, with the active frequency first. Write $\mathbb P_{x,y}$ for the law given the starting frequencies, and $X_1^N,Y_1^M$ for the next active and dormant frequencies. Under $\mathbb P_{x,y}$, let $Z,U,V$ count the type-$a$ individuals among the $c$ germinating seeds, the $N-c$ offspring produced directly into the active population, and the $c$ newly produced dormant seeds, respectively. Then

$$
\mathbb P_{x,y}(X_1^N=\bar x,\ Y_1^M=\bar y)
=\sum_{i=0}^{c}\mathbb P_{x,y}(Z=i)\,\mathbb P_{x,y}(U=N\bar x-i)\,\mathbb P_{x,y}(V=M\bar y-My+i).
$$

Here $Z$ has the hypergeometric law for a sample of size $c$ from $M$ seeds, of which $My$ are type $a$. The laws of $U$ and $V$ are binomial with $N-c$ and $c$ trials, respectively, and success probability $x$ in both cases. A count outside its support has probability zero.

## Proof

First fix the initial type configurations. In the sampling construction of Section 2.1, choose a uniform subset of $c$ dormant labels for germination and make the two multinomial offspring samples from the active labels. By assumption, the germination sample and the two batches of parent choices use independent randomness. The uniform subset gives the hypergeometric count. Within each offspring batch, the parent choices are independent and uniform with replacement; each copied type is $a$ with probability $x$, giving the two binomial counts. Thus the joint count law for fixed configurations is a product. Its three factors depend on the configurations only through $x$ and $y$, so conditioning just on those frequencies leaves the same product law.

Now fix $Z=i$. The active count identity forces $U=N\bar x-i$. Of the $My$ original dormant type-$a$ seeds, $My-i$ remain, so the destination dormant count requires $V=M\bar y-(My-i)$. Independence gives the product for these three count events. Summing over the disjoint possibilities for $Z$ gives the kernel.

## Depends on

- [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md)
- [Independent sampling counts in a seed-bank generation](independent-sampling-counts-in-a-seed-bank-generation.md)
- [One-step allele counts in a seed-bank generation](one-step-allele-counts-in-a-seed-bank-generation.md)

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, sampling construction preceding Definition 2.1, Proposition 2.2 and its proof, and Remark 2.3; Appendix, proof of Proposition A.1, count identities immediately before (A.1).
