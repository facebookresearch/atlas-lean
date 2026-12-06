# Sweep

Stream the crossing points of the reference sweep to `emit`. Fuel allows two endpoints per
segment and up to `n * n` crossings, which bounds the number of distinct pairs of segment indices.
The return type exposes failure explicitly rather than silently truncating the reports.
