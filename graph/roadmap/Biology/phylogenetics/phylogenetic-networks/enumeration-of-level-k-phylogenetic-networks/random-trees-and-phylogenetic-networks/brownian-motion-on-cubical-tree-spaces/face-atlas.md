# Face Atlas

Face data for a cubical complex `C`: for each top cell `c` and side `s`, a codimension-one cell
`face c s` whose closed cell is the image under the chart of `c` of the side face `s`; for each
codimension-one cell `f`, a positive number `degree f` and an enumeration `neighbor f` that lists
every top cell incident to `f` exactly once; and for each `c`, `s` and index `j`, an isometry
`identify c s j` of the unit cube that maps coordinates in the selected cube `neighbor (face c s) j`
back to those of `c`, compatibly with the two charts on the shared side face; when the selected cube
is `c` itself, `identify c s j` is the identity.
