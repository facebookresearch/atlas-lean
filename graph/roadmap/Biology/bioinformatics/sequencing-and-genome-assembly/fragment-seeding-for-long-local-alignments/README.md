# Fragment seeding for long local alignments

## Fragments and windows

- [Query fragment](fragment.md)
- [Fragments contained in a window](contained-fragments.md)
- [Guaranteed number of contained fragments](min-contained.md)
- [Membership in the contained fragments](mem-contained-fragments.md)
- [Contained fragments form an interval](contained-fragments-eq-ico.md)
- [Number of contained fragments](card-contained-fragments.md)
- [Lower bound on the number of contained fragments](div-le-card-contained-fragments.md)
- [Upper bound on the number of contained fragments](card-contained-fragments-le.md)
- [Windows that start at a fragment boundary](card-contained-fragments-of-dvd.md)
- [The guaranteed number of fragments is positive](one-le-min-contained.md)
- [Every window contains the guaranteed number of fragments](min-contained-le-card-contained-fragment.md)
- [The guaranteed bound can be strict](min-contained-four-four-lt-card-containe.md)

## Fragments along an alignment

- [Length of a fragment inside the query](length-fragment.md)
- [A contained fragment is a block of the window](take-drop-eq-append-fragment.md)
- [Each contained fragment aligns end to end within the alignment](exists-is-alignment-fragment.md)

## Sensitivity

- [Probability that some fragment is reported](measure-real-bi-union-eq.md)
- [Guaranteed sensitivity](one-sub-pow-le-measure-real-bi-union.md)
- [Fragment-seeding sensitivity](fragment-seeding-sensitivity.md)

## Merging consecutive fragment hits

- [Mergeable run of fragment hits](is-mergeable-run.md)
- [Score of a merged segment](segment-score.md)
- [The score of a merged segment is a sum](segment-score-eq.md)
- [Mergeable runs split and join](is-mergeable-run-iff.md)
- [Span of a mergeable run](pos-le.md)

## The source's model

The model behind the probability $p$ in the sensitivity statement is the source's, and the statement itself takes $p$ and the independence of the fragment reports as given. The source's words, from C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, <https://doi.org/10.1093/bioinformatics/bty597>:

- Section 2.1, "Computing local alignment boundaries": "We assume that alignment errors, i.e, substitutions and indels in a valid alignment, occur independently and follow a Poisson distribution. We also simplify by assuming that k-mers are independent entities in sequences."
- Section 2.1.1, "Proposed algorithm": "Let p be the probability that a fragment is mapped to the desired target position on the reference, computed as described by Jain et al. (2017)."
- Section 2.1.1: "We show that these probability scores are sufficiently high, between 0.92 and 1.00 for alignment error rate thresholds εmax of 10% and 20%, respectively (Fig. 2)."
- Fig. 2 caption: "Most importantly, all the sensitivity scores are consistently above 90%. To compute the probability values, sketch size for Minhash based Jaccard estimation was assumed as 200, and the k-mer size was set to 16."

