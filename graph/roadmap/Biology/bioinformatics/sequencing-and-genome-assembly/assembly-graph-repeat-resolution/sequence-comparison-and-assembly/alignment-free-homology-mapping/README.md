# Alignment-free homology mapping

Whole-genome homology maps and split-read mappings can be computed without full alignment by estimating, from sampled k-mers, which substrings of a query align to a reference at a given identity. The fragment-seeding results, which split the query into fragments to find the long local alignments, are on the pages of [Fragment seeding for long local alignments](../../../fragment-seeding-for-long-local-alignments/README.md), starting from [Fragment-seeding sensitivity](../../../fragment-seeding-for-long-local-alignments/fragment-seeding-sensitivity.md). A plane-sweep filter keeps exactly the mappings that are not dominated by higher-scoring ones along the query.

- [Plane-sweep filtering of dominated alignment segments](plane-sweep-filtering-of-dominated-alignment-segments.md)

## The source's model

The model behind the probability $p$ in the sensitivity statement is the source's, and the statement itself takes $p$ and the independence of the fragment reports as given. The source's words, from C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), <https://doi.org/10.1093/bioinformatics/bty597>:

- Section 2.1, "Computing local alignment boundaries": "We assume that alignment errors, i.e, substitutions and indels in a valid alignment, occur independently and follow a Poisson distribution. We also simplify by assuming that k-mers are independent entities in sequences."
- Section 2.1.1, "Proposed algorithm": "Let p be the probability that a fragment is mapped to the desired target position on the reference, computed as described by Jain et al. (2017)."
- Section 2.1.1: "We show that these probability scores are sufficiently high, between 0.92 and 1.00 for alignment error rate thresholds εmax of 10% and 20%, respectively (Fig. 2)."
- Fig. 2 caption: "To compute the probability values, sketch size for Minhash based Jaccard estimation was assumed as 200, and the k-mer size was set to 16."

