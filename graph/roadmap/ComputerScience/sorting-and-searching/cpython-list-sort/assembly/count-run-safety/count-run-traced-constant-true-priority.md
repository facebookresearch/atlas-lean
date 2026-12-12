# Count Run Traced constant true priority regression

With a deliberately inconsistent constant-true comparator, the first
`next < previous` answer wins: the descending scan advances through the third
entry and returns length three.  This is an observable control-flow witness,
not a claim that comparator calls appear in `AccessTrace`.
