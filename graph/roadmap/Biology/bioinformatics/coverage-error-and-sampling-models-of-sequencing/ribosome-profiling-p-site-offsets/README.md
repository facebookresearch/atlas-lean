# Ribosome profiling P-site offsets

- [Ribosome-profiling read](read.md)
- [3' end of a read](three-prime.md)
- [Reads kept by the flanking length](retained.md)
- [5' occupancy profile](profile5.md)
- [3' occupancy profile](profile3.md)
- [5' search window](window5.md)
- [3' search window](window3.md)
- [Temporary 5' offset](is-temporary-offset5.md)
- [Temporary 3' offset](is-temporary-offset3.md)
- [Read-level offsets](read-offsets.md)
- [Read extremity](extremity.md)
- [Choice by extremity](pick.md)
- [Optimal extremity](optimal-extremity.md)
- [Optimal offset](optimal-offset.md)
- [Occupancy profile by distance from the start codon](extremity-profile.md)
- [Strict local maximum](is-strict-local-max.md)
- [Local maximum distances](local-max-distances.md)
- [Corrected offset](is-corrected-offset.md)
- [Two-step P-site offset estimate](is-two-step-estimate.md)
- [P-site of a read](p-site.md)
- [P-site profile](p-site-profile.md)
- [Upstream in-frame positions](upstream-frame.md)
- [Downstream in-frame positions](downstream-frame.md)
- [In-frame positions of the TIS window](tis-window-frame.md)
- [TIS accuracy score](tis-accuracy-score.md)

## Read ends and windows

- [Kept reads have their 5' ends in the 5' window](retained-iff-mem-window5.md)
- [Kept reads have their 3' ends in the 3' window](retained-iff-mem-window3.md)
- [Kept reads are at least twice the flanking length](two-mul-le-length.md)
- [The 5' profile vanishes outside the 5' window](profile5-eq-zero-of-not-mem.md)
- [The 3' profile vanishes outside the 3' window](profile3-eq-zero-of-not-mem.md)
- [The 3' profile is the shifted 5' profile](profile3-eq-profile5.md)
- [The 3' window is the shifted 5' window](mem-window3-iff.md)
- [Temporary 3' and 5' offsets determine each other](is-temporary-offset3-iff.md)
- [Temporary 5' offsets exist](exists-is-temporary-offset5.md)
- [Temporary 3' offsets exist](exists-is-temporary-offset3.md)

## Modes and the optimal offset

- [The optimal offset is the mode at the optimal extremity](optimal-offset-eq-pick.md)
- [The optimal offset is a mode at its extremity](is-mode-optimal-offset.md)
- [The optimal offset is the more frequent mode](count-le-count-optimal-offset.md)
- [The optimal extremity does not depend on the chosen modes](optimal-extremity-congr.md)

## Local maxima and corrected offsets

- [Strict local maxima of counts are positive](pos.md)
- [3' and 5' local maximum distances correspond](mem-local-max-distances-three-prime-iff.md)
- [Local maximum distances are finite](local-max-distances-finite.md)
- [A temporary offset equal to the optimal one is kept](is-corrected-offset-self-iff.md)
- [A local maximum at the optimal offset is chosen](eq-of-mem.md)
- [Corrected offsets agree up to reflection](eq-or-add-eq.md)
- [Corrected offsets exist](exists-is-corrected-offset.md)
- [Two-step estimates exist](exists-is-two-step-estimate.md)

## P-sites and the TIS accuracy score

- [3' offsets as 5' offsets](p-site-three-prime.md)
- [The TIS window splits at the start codon](tis-window-frame-eq.md)
- [Upstream and downstream in-frame positions are disjoint](disjoint-upstream-frame-downstream-frame.md)
- [TIS accuracy score as a share of in-frame signal](tis-accuracy-score-eq.md)
- [The TIS accuracy score is nonnegative](tis-accuracy-score-nonneg.md)
- [The TIS accuracy score is at most one](tis-accuracy-score-le-one.md)
- [The TIS accuracy score is one exactly without upstream in-frame signal](tis-accuracy-score-eq-one-iff.md)
- [Upstream in-frame signal does not raise the score](tis-accuracy-score-le-of-upstream-le.md)
- [More upstream in-frame signal lowers the score](tis-accuracy-score-lt-of-upstream-lt.md)
- [P-site profiles score one exactly without upstream in-frame P-sites](tis-accuracy-score-p-site-profile-eq-one.md)
