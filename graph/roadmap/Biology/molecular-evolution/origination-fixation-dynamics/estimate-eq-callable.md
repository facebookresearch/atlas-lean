# Estimate eq callable

Let the callable mask be a nonempty subset of the surveyed sites, with sensitivity zero
on the surveyed sites outside it and mean loss `FNR < 1` on the mask. The estimate then returns
`n (1 − fdr) / (2 CG (1 − FNR))`, where `CG` is the mask size (Bergeron et al., Step 5).
