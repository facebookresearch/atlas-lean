# Normal admixture raises the mixture copy number of a loss

**Normal admixture raises the mixture copy number of a loss** (derived from Adalsteinsson et
al. 2017, Eq. 2). For a copy number `c < 2` and a subclonal fraction `s < 1`, the subclonal
mixture copy number `n ↦ subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` is strictly
increasing in the non-tumour fraction `n` on all of `ℝ`: a lower tumour fraction moves it in the
same direction as subclonality does (`strictMono_subclonalMixCopy`).
