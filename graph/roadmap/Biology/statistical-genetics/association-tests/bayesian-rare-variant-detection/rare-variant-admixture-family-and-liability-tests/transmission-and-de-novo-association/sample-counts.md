# Sample Counts

`sampleCounts N N₁ N₀ s = ![∑ j, trioCounts (s.1 j) 0, ∑ j, trioCounts (s.1 j) 1,
∑ j, trioCounts (s.1 j) 2, ∑ j, (s.2.1 j).toNat, ∑ j, (s.2.2 j).toNat]` for a sample `s` of `N`
trio states, `N₁` case carrier indicators and `N₀` control carrier indicators: the de novo,
transmitted and non-transmitted counts summed over the trios, then the number of carrier cases
and the number of carrier controls.
