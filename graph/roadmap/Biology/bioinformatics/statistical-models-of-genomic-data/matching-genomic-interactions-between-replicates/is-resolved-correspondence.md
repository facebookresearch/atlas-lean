# Is Resolved Correspondence

A **resolved correspondence** between the interactions of two replicates (IDR2D, Figure 1C–D
and Eq. (1)): a set `P` of pairs `(i, j)` such that

* each `j` is a resolved partner of its `i` (`IsResolvedPartner`);
* `P` is one-to-one: no interaction of either replicate is in two pairs;
* every interaction `i` of replicate 1 that corresponds to some interaction of replicate 2 is in a
  pair, unless one of its resolved partners is paired with another interaction of replicate 1, as
  happens when two interactions of replicate 1 compete for the same partner.

The paired scores of its pairs enter the copula mixture model.
