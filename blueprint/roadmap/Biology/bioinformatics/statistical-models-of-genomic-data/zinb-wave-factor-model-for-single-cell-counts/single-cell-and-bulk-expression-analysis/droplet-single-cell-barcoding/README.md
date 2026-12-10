# Droplet single-cell barcoding

Droplet methods for single-cell RNA sequencing encapsulate cells with barcoded beads in emulsion partitions, so that every read carries a cell barcode and a unique molecular identifier (UMI). Two pieces of mathematics govern the data: Poisson loading of cells into partitions, which sets the multiplet rate, and Bayesian correction of sequencing errors in barcodes.

- [Barnyard estimator of the multiplet rate](barnyard-estimator-of-the-multiplet-rate.md)
- [The barnyard estimate of an equal mixture](barnyard-estimator-one-half.md)
- [Expected fraction of mixed barcodes](integral-mixed-fraction.md)
- [The expected mixed-barcode fraction is at least `2p(1 - p)` times the multiplet rate](le-integral-mixed-fraction.md)
- [Bias of the barnyard estimator](integral-barnyard-estimator.md)
- [Under Poisson loading the barnyard estimator is strictly biased upward](lt-integral-barnyard-estimator-of-poisso.md)
- [Posterior correction of cell barcodes at Hamming distance one](posterior-correction-of-cell-barcodes-at-hamming.md)
- [Merging UMIs at Hamming distance one](merging-umis-at-hamming-distance-one.md)
- [Counting reads sharing barcode, UMI and gene once](counting-reads-sharing-barcode-umi-and-gene-once.md)
