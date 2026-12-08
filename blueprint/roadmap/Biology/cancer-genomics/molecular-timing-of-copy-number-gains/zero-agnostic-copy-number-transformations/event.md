# Zero-agnostic copy number event

**Zero-agnostic copy number event** (Schmidt, Sashittal and Raphael 2023, Definition 3). For
loci `s ≤ t` and a sign `b`, a unit of `ℤ` (`1` or `-1`), the event `c_{s,t,b}` maps a copy
number profile `p : Fin n → ℤ` to the profile with entries `c_{s,t,b}(p) i = p i + b` for
`s ≤ i ≤ t` and `p i` otherwise, whether or not some of these copy numbers are `0`. The definition
accepts any `s` and `t`, and gives the identity when `t < s`; only events with `s ≤ t` count
towards the ZCNT distance.
