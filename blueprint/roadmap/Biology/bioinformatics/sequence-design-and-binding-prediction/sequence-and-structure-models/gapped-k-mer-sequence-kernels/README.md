# Gapped k-mer sequence kernels

Regulatory DNA sequences such as enhancers are recognized by short, degenerate transcription-factor binding motifs. Counting contiguous $k$-mers becomes sparse and noisy as $k$ grows; counting gapped $k$-mers (words of length $l$ with only $k$ informative positions) keeps the features robust, and the induced string kernel for support vector machines can be evaluated from mismatch counts between pairs of $l$-mers without enumerating the feature space.

- [Gapped k-mer kernel](gapped-k-mer-kernel-and-mismatch-profile.md)
- [Mismatch-profile formula and properties of the gapped k-mer kernel](gkm-kernel-mismatch-profile.md)
- [Mismatch-profile formula for the gapped k-mer kernel](mismatch-profile-formula-for-the-gapped-k-mer-kernel.md)
